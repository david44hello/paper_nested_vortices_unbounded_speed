-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Nest
public import NestedVortices.Oseen
public import NestedVortices.SmoothToWeak

/-!
# The heat flow of one vortex
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- The heat flow at the time `s` of the vortex `g(|y|) y^⊥` with radius one. -/
def heatVortex (g : Cutoff) (s : ℝ) (y : Plane) : Plane :=
  if s ≤ 0 then scaledVortex g 1 1 y else ∫ z, heatKernel s (y - z) • scaledVortex g 1 1 z

/-! ### Integration with a parameter over a fixed compact set -/

private lemma heatVortex_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L M : E →L[ℝ] F) (x : E) :
    (L + M) x = L x + M x := rfl

private lemma heatVortex_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (L : E →L[ℝ] F) (x : E) :
    (c • L) x = c • L x := rfl

section CompactIntegral

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasureSpace Z] [BorelSpace Z] [IsLocallyFiniteMeasure (volume : Measure Z)]

private lemma heatVortex_compact_deriv
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set Z} (hK : IsCompact K) {f : X × Z → E} (hf : ContDiff ℝ ∞ f) (x : X) :
    HasFDerivAt (fun y => ∫ z in K, f (y, z))
      (∫ z in K, (fderiv ℝ f (x, z)).comp (ContinuousLinearMap.inl ℝ X Z)) x := by
  let D : X × Z → X →L[ℝ] E :=
    fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ X Z)
  have hD : ContDiff ℝ ∞ D :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  have hdc : ∀ y, Continuous fun z => D (y, z) := fun y =>
    hD.continuous.comp (continuous_const.prodMk continuous_id)
  have hfc : ∀ y, Continuous fun z => f (y, z) := fun y =>
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
      hD.continuous.continuousOn
  have hm : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (fun z => f (y, z)) (volume.restrict K) :=
    Eventually.of_forall fun y =>
      (hfc y).continuousOn.aestronglyMeasurable_of_isCompact hK hK.measurableSet
  have hi : Integrable (fun z => f (x, z)) (volume.restrict K) :=
    (hfc x).continuousOn.integrableOn_compact hK
  have hm' : AEStronglyMeasurable (fun z => D (x, z)) (volume.restrict K) :=
    (hdc x).continuousOn.aestronglyMeasurable_of_isCompact hK hK.measurableSet
  have hb : ∀ᵐ z ∂(volume.restrict K), ∀ y ∈ Metric.ball x 1, ‖D (y, z)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz y hy
    exact hC (y, z) ⟨Metric.ball_subset_closedBall hy, hz⟩
  have hbi : Integrable (fun _ : Z => C) (volume.restrict K) :=
    integrableOn_const hK.measure_lt_top.ne
  have hd : ∀ᵐ z ∂(volume.restrict K), ∀ y ∈ Metric.ball x 1,
      HasFDerivAt (fun w => f (w, z)) (D (y, z)) y := by
    refine ae_of_all _ fun z y _ => ?_
    have hp : HasFDerivAt (fun w : X => (w, z))
        (ContinuousLinearMap.inl ℝ X Z) y :=
      hasFDerivAt_prodMk_left _ _
    exact HasFDerivAt.comp y (hf.differentiable (by simp) (y, z)).hasFDerivAt hp
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict K) (F := fun y z => f (y, z))
    (F' := fun y z => D (y, z)) (x₀ := x) (bound := fun _ => C)
    (s := Metric.ball x 1) (Metric.ball_mem_nhds x one_pos) hm hi hm' hb hbi hd

private lemma heatVortex_compact_smooth_aux {K : Set Z} (hK : IsCompact K) (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : X × Z → E), ContDiff ℝ ∞ f →
      ContDiff ℝ n (fun x => ∫ z in K, f (x, z)) := by
  induction n with
  | zero =>
    intro E _ _ _ f hf
    have hd : Differentiable ℝ (fun x => ∫ z in K, f (x, z)) :=
      fun x => (heatVortex_compact_deriv hK hf x).differentiableAt
    simpa only [Nat.cast_zero, contDiff_zero] using hd.continuous
  | succ n ih =>
    intro E _ _ _ f hf
    let D : X × Z → X →L[ℝ] E :=
      fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ X Z)
    have hD : ContDiff ℝ ∞ D :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
    have hd : Differentiable ℝ (fun x => ∫ z in K, f (x, z)) :=
      fun x => (heatVortex_compact_deriv hK hf x).differentiableAt
    have he : fderiv ℝ (fun x => ∫ z in K, f (x, z)) =
        fun x => ∫ z in K, D (x, z) :=
      funext fun x => (heatVortex_compact_deriv hK hf x).fderiv
    have hc : ContDiff ℝ n (fderiv ℝ (fun x => ∫ z in K, f (x, z))) := by
      rw [he]
      exact ih D hD
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    first
      | exact ⟨hd, hc⟩
      | exact ⟨hd, by simp, hc⟩

private lemma heatVortex_compact_smooth
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set Z} (hK : IsCompact K) {f : X × Z → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ z in K, f (x, z)) := by
  rw [contDiff_infty]
  exact fun n => heatVortex_compact_smooth_aux hK n f hf

end CompactIntegral

/-! ### Scalar heat flows in logarithmic time

We write the physical time as `exp t`. This allows us to use smooth functions on
the whole parameter space throughout the construction.
-/

private def heatVortex_data (f : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ x, 2 < ‖x‖ → f x = 0

private def heatVortex_d (i : Fin 2) (f : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ f x (basisVec i)

private def heatVortex_L (f : Plane → ℝ) (x : Plane) : ℝ :=
  heatVortex_d 0 (heatVortex_d 0 f) x + heatVortex_d 1 (heatVortex_d 1 f) x

private def heatVortex_K (t : ℝ) (x : Plane) : ℝ :=
  heatKernel (Real.exp t) x

private def heatVortex_H (f : Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  ∫ z, heatVortex_K t (x - z) * f z

private lemma heatVortex_d_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (heatVortex_d i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma heatVortex_d_data {f : Plane → ℝ} (hf : heatVortex_data f) (i : Fin 2) :
    heatVortex_data (heatVortex_d i f) := by
  refine ⟨heatVortex_d_smooth hf.1 i, fun x hx => ?_⟩
  rw [heatVortex_d, fderiv_eq_zero_of_le_norm hf.1 hf.2 hx.le]
  rfl

private lemma heatVortex_L_data {f : Plane → ℝ} (hf : heatVortex_data f) :
    heatVortex_data (heatVortex_L f) := by
  have h0 := heatVortex_d_data (heatVortex_d_data hf 0) 0
  have h1 := heatVortex_d_data (heatVortex_d_data hf 1) 1
  refine ⟨h0.1.add h1.1, fun x hx => ?_⟩
  rw [heatVortex_L, h0.2 x hx, h1.2 x hx, add_zero]

private lemma heatVortex_data_compact {f : Plane → ℝ} (hf : heatVortex_data f) :
    HasCompactSupport f :=
  hasCompactSupport_of_norm hf.2

private lemma heatVortex_K_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => heatVortex_K p.1 p.2) := by
  have ht : ContDiff ℝ ∞ (fun p : ℝ × Plane => Real.exp p.1) :=
    Real.contDiff_exp.comp contDiff_fst
  have hx : ContDiff ℝ ∞ (fun p : ℝ × Plane => ‖p.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × Plane => 4 * Real.pi * Real.exp p.1) :=
    contDiff_const.mul ht
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × Plane => 4 * Real.exp p.1) :=
    contDiff_const.mul ht
  have hi : ContDiff ℝ ∞ (fun p : ℝ × Plane => (4 * Real.pi * Real.exp p.1)⁻¹) := by
    first
      | exact h1.inv (fun p => by positivity)
      | exact h1.inv₀ (fun p => by positivity)
  have he : ContDiff ℝ ∞
      (fun p : ℝ × Plane => -‖p.2‖ ^ 2 / (4 * Real.exp p.1)) :=
    hx.neg.div h2 (fun p => by positivity)
  exact hi.mul (Real.contDiff_exp.comp he)

private lemma heatVortex_K_slice (t : ℝ) : ContDiff ℝ ∞ (heatVortex_K t) :=
  contDiff_slice heatVortex_K_smooth t

private lemma heatVortex_integrable {f : Plane → ℝ} (hf : heatVortex_data f)
    {k : Plane → ℝ} (hk : Continuous k) (x : Plane) :
    Integrable fun z => k (x - z) * f z := by
  have hc : Continuous fun z => k (x - z) * f z :=
    (hk.comp (continuous_const.sub continuous_id)).mul hf.1.continuous
  exact hc.integrable_of_hasCompactSupport (heatVortex_data_compact hf).mul_left

private lemma heatVortex_H_smooth {f : Plane → ℝ} (hf : heatVortex_data f) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => heatVortex_H f p.1 p.2) := by
  let B := Metric.closedBall (0 : Plane) 2
  let G : (ℝ × Plane) × Plane → ℝ :=
    fun p => heatVortex_K p.1.1 (p.1.2 - p.2) * f p.2
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞
        (fun p : (ℝ × Plane) × Plane => (p.1.1, p.1.2 - p.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).sub contDiff_snd)
    exact (heatVortex_K_smooth.comp h1).mul (hf.1.comp contDiff_snd)
  have hB : IsCompact B := isCompact_closedBall _ _
  have he : (fun p : ℝ × Plane => heatVortex_H f p.1 p.2) =
      fun p => ∫ z in B, G (p, z) := by
    funext p
    rw [← integral_indicator hB.measurableSet]
    unfold heatVortex_H
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      change heatVortex_K p.1 (p.2 - z) * f z = 0
      rw [hf.2 z (by simpa [B] using hz), mul_zero]
  rw [he]
  exact heatVortex_compact_smooth hB hG

private lemma heatVortex_H_slice {f : Plane → ℝ} (hf : heatVortex_data f) (t : ℝ) :
    ContDiff ℝ ∞ (heatVortex_H f t) :=
  contDiff_slice (heatVortex_H_smooth hf) t

/-! ### The heat equation of the kernel -/

private lemma heatVortex_inner_basis (x : Plane) (i : Fin 2) :
    ⟪x, basisVec i⟫_ℝ = x i := by
  rw [inner_eq]
  fin_cases i <;> simp

private lemma heatVortex_basis_diag (i : Fin 2) : basisVec i i = 1 := by
  fin_cases i <;> simp

private lemma heatVortex_K_d (t : ℝ) (i : Fin 2) (x : Plane) :
    heatVortex_d i (heatVortex_K t) x =
      heatVortex_K t x * (-(2 * Real.exp t)⁻¹ * x i) := by
  let s := Real.exp t
  have hs : 0 < s := Real.exp_pos _
  let h : ℝ → ℝ := fun u =>
    (4 * Real.pi * s)⁻¹ * Real.exp (-u / (4 * s))
  have hd : HasDerivAt h (heatVortex_K t x * (-1 / (4 * s))) (‖x‖ ^ 2) := by
    have h1 := (((hasDerivAt_id' (‖x‖ ^ 2)).fun_neg.div_const (4 * s)).exp).const_mul
      ((4 * Real.pi * s)⁻¹)
    refine h1.congr_deriv ?_
    change (4 * Real.pi * s)⁻¹ *
      (Real.exp (-‖x‖ ^ 2 / (4 * s)) * (-1 / (4 * s))) =
      ((4 * Real.pi * s)⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * s))) * (-1 / (4 * s))
    ring
  have h2 : HasFDerivAt (heatVortex_K t)
      ((heatVortex_K t x * (-1 / (4 * s))) • ((2 : ℝ) • innerSL ℝ x)) x :=
    hasFDerivAt_comp_norm_sq hd
  rw [heatVortex_d, h2.fderiv]
  change heatVortex_K t x * (-1 / (4 * s)) * (2 * ⟪x, basisVec i⟫_ℝ) =
    heatVortex_K t x * (-(2 * s)⁻¹ * x i)
  rw [heatVortex_inner_basis]
  field_simp
  <;> ring

private lemma heatVortex_d_mul {f h : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (i : Fin 2) (x : Plane) :
    heatVortex_d i (fun y => f y * h y) x =
      f x * heatVortex_d i h x + h x * heatVortex_d i f x := by
  have hd : HasFDerivAt (fun y => f y * h y) _ x :=
    (hf.differentiable (by simp) x).hasFDerivAt.mul
      (hh.differentiable (by simp) x).hasFDerivAt
  unfold heatVortex_d
  rw [hd.fderiv]
  rfl

private lemma heatVortex_K_dd (t : ℝ) (i : Fin 2) (x : Plane) :
    heatVortex_d i (heatVortex_d i (heatVortex_K t)) x =
      heatVortex_K t x *
        ((-(2 * Real.exp t)⁻¹ * x i) ^ 2 - (2 * Real.exp t)⁻¹) := by
  let a : ℝ := -(2 * Real.exp t)⁻¹
  let q : Plane → ℝ := fun z => a * z i
  let e := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i
  have hq : ContDiff ℝ ∞ q := contDiff_const.mul e.contDiff
  have hqd : heatVortex_d i q x = a := by
    have hd : HasFDerivAt q (a • e) x := e.hasFDerivAt.const_mul a
    rw [heatVortex_d, hd.fderiv]
    change a * basisVec i i = a
    rw [heatVortex_basis_diag, mul_one]
  have he : heatVortex_d i (heatVortex_K t) =
      fun z => heatVortex_K t z * q z :=
    funext fun z => heatVortex_K_d t i z
  rw [he, heatVortex_d_mul (heatVortex_K_slice t) hq, hqd, heatVortex_K_d]
  unfold q a
  ring

private lemma heatVortex_K_time (t : ℝ) (x : Plane) :
    HasDerivAt (fun u => heatVortex_K u x)
      (Real.exp t * heatVortex_L (heatVortex_K t) x) t := by
  have ht := Real.hasDerivAt_exp t
  have h1 : HasDerivAt (fun u => 4 * Real.pi * Real.exp u)
      (4 * Real.pi * Real.exp t) t := ht.const_mul _
  have h2 : HasDerivAt (fun u => 4 * Real.exp u) (4 * Real.exp t) t :=
    ht.const_mul _
  have h3 := h1.fun_inv (by positivity)
  have h4 := ((hasDerivAt_const t (-‖x‖ ^ 2)).fun_div h2 (by positivity)).exp
  have h5 : HasDerivAt (fun u => heatVortex_K u x) _ t := h3.mul h4
  refine h5.congr_deriv ?_
  rw [heatVortex_L, heatVortex_K_dd, heatVortex_K_dd]
  unfold heatVortex_K heatKernel
  rw [norm_sq_eq x]
  have hp := Real.pi_pos
  have he := Real.exp_pos t
  field_simp
  <;> ring

/-! ### Moving a spatial derivative between the two factors -/

private lemma heatVortex_move {f k : Plane → ℝ} (hf : heatVortex_data f)
    (hk : ContDiff ℝ ∞ k) (i : Fin 2) (x : Plane) :
    (∫ z, heatVortex_d i k (x - z) * f z) =
      ∫ z, k (x - z) * heatVortex_d i f z := by
  let G : Plane → ℝ := fun z => k (x - z) * f z
  have hG : ContDiff ℝ ∞ G :=
    (hk.comp (contDiff_const.sub contDiff_id)).mul hf.1
  have hc : HasCompactSupport G := (heatVortex_data_compact hf).mul_left
  have he : ∀ z, fderiv ℝ G z (basisVec i) =
      k (x - z) * heatVortex_d i f z - heatVortex_d i k (x - z) * f z := by
    intro z
    have h1 : HasFDerivAt (fun w : Plane => x - w)
        (-(ContinuousLinearMap.id ℝ Plane)) z := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) z).const_sub x
    have h2 : HasFDerivAt (fun w => k (x - w))
        ((fderiv ℝ k (x - z)).comp (-(ContinuousLinearMap.id ℝ Plane))) z :=
      HasFDerivAt.comp z (hk.differentiable (by simp) _).hasFDerivAt h1
    have h3 : HasFDerivAt G _ z :=
      h2.mul (hf.1.differentiable (by simp) z).hasFDerivAt
    rw [h3.fderiv]
    simp [heatVortex_d]
    <;> ring
  have h0 := integral_fderiv_apply_eq_zero (hG.of_le (by simp)) hc (basisVec i)
  have i1 := heatVortex_integrable (heatVortex_d_data hf i) hk.continuous x
  have i2 := heatVortex_integrable hf (heatVortex_d_smooth hk i).continuous x
  simp_rw [he] at h0
  rw [integral_sub i1 i2] at h0
  exact (sub_eq_zero.mp h0).symm

private lemma heatVortex_line (x v : Plane) :
    HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
  have h : HasDerivAt (fun r : ℝ => r • v) ((1 : ℝ) • v) 0 := (hasDerivAt_id' (0 : ℝ)).smul_const v
  rw [one_smul] at h
  exact h.const_add x

private lemma heatVortex_H_d {f : Plane → ℝ} (hf : heatVortex_data f)
    (t : ℝ) (i : Fin 2) :
    heatVortex_d i (heatVortex_H f t) = heatVortex_H (heatVortex_d i f) t := by
  funext x
  let e := basisVec i
  let G : ℝ × Plane → ℝ :=
    fun p => heatVortex_K t (x + p.1 • e - p.2) * f p.2
  have hk := heatVortex_K_slice t
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞
        (fun p : ℝ × Plane => x + p.1 • e - p.2) :=
      (contDiff_const.add (contDiff_fst.smul contDiff_const)).sub contDiff_snd
    exact (hk.comp h1).mul (hf.1.comp contDiff_snd)
  have hs : ∀ r z, 2 < ‖z‖ → G (r, z) = 0 := by
    intro r z hz
    change heatVortex_K t (x + r • e - z) * f z = 0
    rw [hf.2 z hz, mul_zero]
  have hd := hasDerivAt_integral_slice hG hs 0
  have he : ∀ z, deriv (fun r => G (r, z)) 0 =
      heatVortex_d i (heatVortex_K t) (x - z) * f z := by
    intro z
    have h1 : HasDerivAt (fun r : ℝ => x + r • e - z) e 0 :=
      (heatVortex_line x e).sub_const z
    have h2 : HasDerivAt (fun r : ℝ => heatVortex_K t (x + r • e - z))
        (fderiv ℝ (heatVortex_K t) (x + (0 : ℝ) • e - z) e) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (f := fun r : ℝ => x + r • e - z) (l := heatVortex_K t)
        (hk.differentiable (by simp) _).hasFDerivAt h1
    have h3 : HasDerivAt (fun r => G (r, z))
        (fderiv ℝ (heatVortex_K t) (x + (0 : ℝ) • e - z) e * f z) 0 :=
      h2.mul_const (f z)
    rw [h3.deriv, zero_smul, add_zero]
    rfl
  simp_rw [he] at hd
  rw [heatVortex_move hf hk i x] at hd
  have ha : HasDerivAt (fun r : ℝ => heatVortex_H f t (x + r • e))
      (fderiv ℝ (heatVortex_H f t) (x + (0 : ℝ) • e) e) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun r : ℝ => x + r • e)
      (l := heatVortex_H f t)
      ((heatVortex_H_slice hf t).differentiable (by simp) _).hasFDerivAt
      (heatVortex_line x e)
  rw [zero_smul, add_zero] at ha
  exact ha.unique hd

private lemma heatVortex_H_L {f : Plane → ℝ} (hf : heatVortex_data f)
    (t : ℝ) (x : Plane) :
    heatVortex_L (heatVortex_H f t) x = heatVortex_H (heatVortex_L f) t x := by
  have h0 := heatVortex_d_data (heatVortex_d_data hf 0) 0
  have h1 := heatVortex_d_data (heatVortex_d_data hf 1) 1
  have hk := (heatVortex_K_slice t).continuous
  rw [heatVortex_L, heatVortex_H_d hf, heatVortex_H_d hf,
    heatVortex_H_d (heatVortex_d_data hf 0),
    heatVortex_H_d (heatVortex_d_data hf 1)]
  unfold heatVortex_H heatVortex_L
  simp_rw [mul_add]
  exact (integral_add (heatVortex_integrable h0 hk x)
    (heatVortex_integrable h1 hk x)).symm

private lemma heatVortex_H_time {f : Plane → ℝ} (hf : heatVortex_data f)
    (t : ℝ) (x : Plane) :
    HasDerivAt (fun u => heatVortex_H f u x)
      (Real.exp t * heatVortex_H (heatVortex_L f) t x) t := by
  let G : ℝ × Plane → ℝ := fun p => heatVortex_K p.1 (x - p.2) * f p.2
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × Plane => (p.1, x - p.2)) :=
      contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
    exact (heatVortex_K_smooth.comp h1).mul (hf.1.comp contDiff_snd)
  have hs : ∀ u z, 2 < ‖z‖ → G (u, z) = 0 := by
    intro u z hz
    change heatVortex_K u (x - z) * f z = 0
    rw [hf.2 z hz, mul_zero]
  have hd := hasDerivAt_integral_slice hG hs t
  have he : ∀ z, deriv (fun u => G (u, z)) t =
      Real.exp t * (heatVortex_L (heatVortex_K t) (x - z) * f z) := by
    intro z
    have h : HasDerivAt (fun u => G (u, z))
        (Real.exp t * heatVortex_L (heatVortex_K t) (x - z) * f z) t :=
      (heatVortex_K_time t (x - z)).mul_const (f z)
    rw [h.deriv, mul_assoc]
  have hk := heatVortex_K_slice t
  have hm : ∀ i : Fin 2,
      (∫ z, heatVortex_d i (heatVortex_d i (heatVortex_K t)) (x - z) * f z) =
        heatVortex_H (heatVortex_d i (heatVortex_d i f)) t x := by
    intro i
    rw [heatVortex_move hf (heatVortex_d_smooth hk i) i x,
      heatVortex_move (heatVortex_d_data hf i) hk i x]
    rfl
  have hi : ∀ i : Fin 2, Integrable fun z =>
      heatVortex_d i (heatVortex_d i (heatVortex_K t)) (x - z) * f z :=
    fun i => heatVortex_integrable hf
      (heatVortex_d_smooth (heatVortex_d_smooth hk i) i).continuous x
  have hsum : (∫ z, heatVortex_L (heatVortex_K t) (x - z) * f z) =
      heatVortex_H (heatVortex_L f) t x := by
    rw [← heatVortex_H_L hf t x]
    unfold heatVortex_L
    simp_rw [add_mul]
    rw [integral_add (hi 0) (hi 1), hm 0, hm 1,
      heatVortex_H_d hf, heatVortex_H_d hf,
      heatVortex_H_d (heatVortex_d_data hf 0),
      heatVortex_H_d (heatVortex_d_data hf 1)]
  simp_rw [he] at hd
  rw [integral_const_mul, hsum] at hd
  exact hd

/-! ### A Gaussian estimate uniform down to time zero -/

private lemma heatVortex_K_mass (s : ℝ) (hs : 0 < s) (x : Plane) :
    (∫ z, heatKernel s (x - z)) = 1 := by
  have he : (fun z => heatKernel s (x - z)) =
      fun z => heatKernel s (z - x) := by
    funext z
    rw [heatKernel, heatKernel, norm_sub_rev]
  rw [he, integral_sub_right_eq_self (μ := (volume : Measure Plane))
    (heatKernel s) x, integral_heatKernel hs]

private lemma heatVortex_K_integrable (s : ℝ) (hs : 0 < s) (x : Plane) :
    Integrable fun z => heatKernel s (x - z) := by
  by_contra h
  have h1 := heatVortex_K_mass s hs x
  rw [integral_undef h] at h1
  exact zero_ne_one h1

private lemma heatVortex_gaussian_exponent {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (has : 16 * a * s ≤ 1) (x z : Plane) (hz : ‖z‖ ≤ 2) :
    -‖x - z‖ ^ 2 / (4 * s) ≤
      -‖x - z‖ ^ 2 / (4 * (2 * s)) + (8 * a + -a * ‖x‖ ^ 2) := by
  have h1 : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - z) z
  have h2 : ‖x‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 8 := by
    have h3 := pow_le_pow_left₀ (norm_nonneg x) h1 2
    nlinarith [sq_nonneg (‖x - z‖ - ‖z‖), norm_nonneg z]
  have h3 : 2 * a ≤ 1 / (8 * s) :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖x - z‖)
  have h5 := mul_le_mul_of_nonneg_left h2 ha.le
  calc
    -‖x - z‖ ^ 2 / (4 * s)
        = -‖x - z‖ ^ 2 / (4 * (2 * s)) - 1 / (8 * s) * ‖x - z‖ ^ 2 := by
            field_simp
            <;> ring
    _ ≤ _ := by linarith

private lemma heatVortex_K_bound {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (has : 16 * a * s ≤ 1) (x z : Plane) (hz : ‖z‖ ≤ 2) :
    heatKernel s (x - z) ≤
      2 * Real.exp (8 * a) * Real.exp (-a * ‖x‖ ^ 2) *
        heatKernel (2 * s) (x - z) := by
  have he := Real.exp_le_exp.2 (heatVortex_gaussian_exponent hs ha has x z hz)
  rw [Real.exp_add, Real.exp_add] at he
  have hp : 0 < Real.pi := Real.pi_pos
  have hc : (4 * Real.pi * s)⁻¹ = 2 * (4 * Real.pi * (2 * s))⁻¹ := by
    field_simp
    <;> ring
  unfold heatKernel
  calc
    _ ≤ (4 * Real.pi * s)⁻¹ *
        (Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * s))) *
          (Real.exp (8 * a) * Real.exp (-a * ‖x‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [hc]; ring

private lemma heatVortex_H_bound {f : Plane → ℝ} (hf : heatVortex_data f)
    {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 16 * a * Real.exp t ≤ 1 → ∀ x : Plane,
      |heatVortex_H f t x| ≤ M * Real.exp (-a * ‖x‖ ^ 2) := by
  obtain ⟨B, hB⟩ :=
    (heatVortex_data_compact hf).exists_bound_of_continuous hf.1.continuous
  let D := max B 1
  have hD : 0 < D := lt_max_of_lt_right one_pos
  have hDf : ∀ z, |f z| ≤ D := fun z =>
    (show |f z| ≤ B by simpa only [Real.norm_eq_abs] using hB z).trans (le_max_left _ _)
  refine ⟨2 * Real.exp (8 * a) * D, by positivity, fun t ht x => ?_⟩
  let s := Real.exp t
  have hs : 0 < s := Real.exp_pos t
  let C := 2 * Real.exp (8 * a) * D * Real.exp (-a * ‖x‖ ^ 2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hpt : ∀ z, ‖heatVortex_K t (x - z) * f z‖ ≤
      C * heatKernel (2 * s) (x - z) := by
    intro z
    by_cases hz : ‖z‖ ≤ 2
    · change ‖heatKernel s (x - z) * f z‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg hs _)]
      calc
        _ ≤ (2 * Real.exp (8 * a) * Real.exp (-a * ‖x‖ ^ 2) *
            heatKernel (2 * s) (x - z)) * D :=
          mul_le_mul (heatVortex_K_bound hs ha ht x z hz) (hDf z)
            (abs_nonneg _) (mul_nonneg (by positivity)
              (heatKernel_nonneg (by positivity) _))
        _ = _ := by unfold C; ring
    · rw [hf.2 z (not_le.1 hz), mul_zero, norm_zero]
      exact mul_nonneg hC (heatKernel_nonneg (by positivity) _)
  have hi := heatVortex_integrable hf (heatVortex_K_slice t).continuous x
  have hi' : Integrable (fun z => C * heatKernel (2 * s) (x - z)) :=
    (heatVortex_K_integrable (2 * s) (by positivity) x).const_mul C
  change |∫ z, heatVortex_K t (x - z) * f z| ≤ C
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖heatVortex_K t (x - z) * f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * heatKernel (2 * s) (x - z) :=
      integral_mono hi.norm hi' hpt
    _ = C := by
      rw [integral_const_mul, heatVortex_K_mass _ (by positivity), mul_one]

/-! ### Products of scalar heat flows integrated along a ray -/

private def heatVortex_pair (f h : Plane → ℝ) (t r : ℝ) : ℝ :=
  heatVortex_H f t (r • basisVec 0) * heatVortex_H h t (r • basisVec 0)

private def heatVortex_ray (f h : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), heatVortex_pair f h t r

private lemma heatVortex_pair_cont {f h : Plane → ℝ}
    (hf : heatVortex_data f) (hh : heatVortex_data h) (t : ℝ) :
    Continuous (heatVortex_pair f h t) := by
  have hc : Continuous (fun r : ℝ => r • basisVec 0) :=
    continuous_id.smul continuous_const
  exact ((heatVortex_H_slice hf t).continuous.comp hc).mul
    ((heatVortex_H_slice hh t).continuous.comp hc)

private lemma heatVortex_pair_bound {f h : Plane → ℝ}
    (hf : heatVortex_data f) (hh : heatVortex_data h) {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ t, 16 * a * Real.exp t ≤ 1 →
      ∀ r R : ℝ, 0 ≤ R → R ≤ |r| →
        |heatVortex_pair f h t r| ≤
          M * Real.exp (-a * R ^ 2) * Real.exp (-a * r ^ 2) := by
  obtain ⟨B, hB, hfb⟩ := heatVortex_H_bound hf ha
  obtain ⟨D, hD, hhb⟩ := heatVortex_H_bound hh ha
  refine ⟨B * D, mul_pos hB hD, fun t ht r R hR hRr => ?_⟩
  have h1 := hfb t ht (r • basisVec 0)
  have h2 := hhb t ht (r • basisVec 0)
  rw [norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, sq_abs] at h1 h2
  have h3 : R ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs r]
    exact pow_le_pow_left₀ hR hRr 2
  have h4 : Real.exp (-a * r ^ 2) ≤ Real.exp (-a * R ^ 2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h3 (neg_nonpos.2 ha.le))
  unfold heatVortex_pair
  rw [abs_mul]
  calc
    _ ≤ B * Real.exp (-a * R ^ 2) * (D * Real.exp (-a * r ^ 2)) :=
      mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h4 hB.le)) h2
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma heatVortex_real_gaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun r : ℝ => Real.exp (-a * r ^ 2)) := by
  first
    | exact integrable_exp_neg_mul_sq ha
    | exact Real.integrable_exp_neg_mul_sq ha

private lemma heatVortex_pair_integrable {f h : Plane → ℝ}
    (hf : heatVortex_data f) (hh : heatVortex_data h) (t : ℝ) :
    Integrable (heatVortex_pair f h t) := by
  let a : ℝ := 1 / (16 * Real.exp t)
  have ha : 0 < a := by unfold a; positivity
  have ht : 16 * a * Real.exp t ≤ 1 := by
    unfold a
    have hp := Real.exp_pos t
    field_simp
    <;> norm_num
  obtain ⟨M, hM, hb⟩ := heatVortex_pair_bound hf hh ha
  refine ((heatVortex_real_gaussian ha).const_mul M).mono'
    (heatVortex_pair_cont hf hh t).aestronglyMeasurable ?_
  refine ae_of_all _ fun r => ?_
  rw [Real.norm_eq_abs]
  simpa using hb t ht r 0 le_rfl (abs_nonneg r)

private lemma heatVortex_pair_time {f h : Plane → ℝ}
    (hf : heatVortex_data f) (hh : heatVortex_data h) (t r : ℝ) :
    HasDerivAt (fun u => heatVortex_pair f h u r)
      (Real.exp t * (heatVortex_pair (heatVortex_L f) h t r +
        heatVortex_pair f (heatVortex_L h) t r)) t := by
  have hd := (heatVortex_H_time hf t (r • basisVec 0)).mul
    (heatVortex_H_time hh t (r • basisVec 0))
  refine hd.congr_deriv ?_
  unfold heatVortex_pair
  ring

private lemma heatVortex_ray_time {f h : Plane → ℝ}
    (hf : heatVortex_data f) (hh : heatVortex_data h) (t : ℝ) :
    HasDerivAt (heatVortex_ray f h)
      (Real.exp t * (heatVortex_ray (heatVortex_L f) h t +
        heatVortex_ray f (heatVortex_L h) t)) t := by
  let a : ℝ := 1 / (16 * Real.exp (t + 1))
  have ha : 0 < a := by unfold a; positivity
  have hm : ∀ u ∈ Metric.ball t 1, Real.exp u ≤ Real.exp (t + 1) := by
    intro u hu
    rw [Real.ball_eq_Ioo] at hu
    exact Real.exp_le_exp.2 hu.2.le
  have ht : ∀ u ∈ Metric.ball t 1, 16 * a * Real.exp u ≤ 1 := by
    intro u hu
    calc
      _ ≤ 16 * a * Real.exp (t + 1) :=
        mul_le_mul_of_nonneg_left (hm u hu) (by positivity)
      _ = 1 := by
        unfold a
        have hp := Real.exp_pos (t + 1)
        field_simp
  have hLf := heatVortex_L_data hf
  have hLh := heatVortex_L_data hh
  obtain ⟨B, hB, hb⟩ := heatVortex_pair_bound hLf hh ha
  obtain ⟨D, hD, hd⟩ := heatVortex_pair_bound hf hLh ha
  let G : ℝ → ℝ → ℝ := fun u r =>
    Real.exp u * (heatVortex_pair (heatVortex_L f) h u r +
      heatVortex_pair f (heatVortex_L h) u r)
  let C := Real.exp (t + 1) * (B + D)
  have hGc : ∀ u, Continuous (G u) := fun u =>
    continuous_const.mul ((heatVortex_pair_cont hLf hh u).add
      (heatVortex_pair_cont hf hLh u))
  have hbound : ∀ r u, u ∈ Metric.ball t 1 →
      ‖G u r‖ ≤ C * Real.exp (-a * r ^ 2) := by
    intro r u hu
    have h1 : |heatVortex_pair (heatVortex_L f) h u r| ≤
        B * Real.exp (-a * r ^ 2) := by
      simpa using hb u (ht u hu) r 0 le_rfl (abs_nonneg r)
    have h2 : |heatVortex_pair f (heatVortex_L h) u r| ≤
        D * Real.exp (-a * r ^ 2) := by
      simpa using hd u (ht u hu) r 0 le_rfl (abs_nonneg r)
    unfold G
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (t + 1) *
          (B * Real.exp (-a * r ^ 2) + D * Real.exp (-a * r ^ 2)) :=
        mul_le_mul (hm u hu) ((abs_add_le _ _).trans (add_le_add h1 h2))
          (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by unfold C; ring
  have hder : HasDerivAt (heatVortex_ray f h)
      (∫ r in Ioi (0 : ℝ), G t r) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := heatVortex_pair f h) (F' := G) (x₀ := t)
      (s := Metric.ball t 1) (bound := fun r => C * Real.exp (-a * r ^ 2))
      (Metric.ball_mem_nhds t one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun u =>
        (heatVortex_pair_cont hf hh u).aestronglyMeasurable
    · exact (heatVortex_pair_integrable hf hh t).integrableOn
    · exact (hGc t).aestronglyMeasurable
    · exact ae_of_all _ fun r u hu => hbound r u hu
    · exact ((heatVortex_real_gaussian ha).const_mul C).integrableOn
    · exact ae_of_all _ fun r u _ => heatVortex_pair_time hf hh u r
  refine hder.congr_deriv ?_
  have i1 := (heatVortex_pair_integrable hLf hh t).integrableOn
    (s := Ioi (0 : ℝ))
  have i2 := (heatVortex_pair_integrable hf hLh t).integrableOn
    (s := Ioi (0 : ℝ))
  unfold G heatVortex_ray
  rw [integral_const_mul, integral_add i1 i2]

private lemma heatVortex_ray_smooth_aux (n : ℕ) :
    ∀ f h : Plane → ℝ, heatVortex_data f → heatVortex_data h →
      ContDiff ℝ n (heatVortex_ray f h) := by
  induction n with
  | zero =>
    intro f h hf hh
    have hd : Differentiable ℝ (heatVortex_ray f h) :=
      fun t => (heatVortex_ray_time hf hh t).differentiableAt
    simpa only [Nat.cast_zero, contDiff_zero] using hd.continuous
  | succ n ih =>
    intro f h hf hh
    have hd : Differentiable ℝ (heatVortex_ray f h) :=
      fun t => (heatVortex_ray_time hf hh t).differentiableAt
    have he : deriv (heatVortex_ray f h) = fun t =>
        Real.exp t * (heatVortex_ray (heatVortex_L f) h t +
          heatVortex_ray f (heatVortex_L h) t) :=
      funext fun t => (heatVortex_ray_time hf hh t).deriv
    have hc : ContDiff ℝ n (deriv (heatVortex_ray f h)) := by
      rw [he]
      exact Real.contDiff_exp.mul
        ((ih _ _ (heatVortex_L_data hf) hh).add (ih _ _ hf (heatVortex_L_data hh)))
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    first
      | exact ⟨hd, hc⟩
      | exact ⟨hd, by simp, hc⟩

private lemma heatVortex_ray_smooth {f h : Plane → ℝ}
    (hf : heatVortex_data f) (hh : heatVortex_data h) :
    ContDiff ℝ ∞ (heatVortex_ray f h) := by
  rw [contDiff_infty]
  exact fun n => heatVortex_ray_smooth_aux n f h hf hh

private lemma heatVortex_ray_sub {f h : Plane → ℝ}
    (hf : heatVortex_data f) (hh : heatVortex_data h) (t : ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    heatVortex_ray f h t - (∫ r in (0 : ℝ)..R, heatVortex_pair f h t r) =
      ∫ r in Ioi R, heatVortex_pair f h t r := by
  have he : Ioc (0 : ℝ) R ∪ Ioi R = Ioi 0 := by
    ext r
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨hr, -⟩ | hr)
      · exact hr
      · exact hR.trans_lt hr
    · intro hr
      rcases le_or_gt r R with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
  have hdis : Disjoint (Ioc (0 : ℝ) R) (Ioi R) := by
    rw [disjoint_left]
    intro r hr hr'
    exact (not_lt_of_ge hr.2) hr'
  have hi := heatVortex_pair_integrable hf hh t
  have hsum : (∫ r in Ioc (0 : ℝ) R ∪ Ioi R, heatVortex_pair f h t r) =
      (∫ r in Ioc (0 : ℝ) R, heatVortex_pair f h t r) +
        ∫ r in Ioi R, heatVortex_pair f h t r :=
    setIntegral_union hdis measurableSet_Ioi hi.integrableOn hi.integrableOn
  rw [he] at hsum
  rw [heatVortex_ray, intervalIntegral.integral_of_le hR, hsum]
  abel

private lemma heatVortex_ray_bound {f h : Plane → ℝ}
    (hf : heatVortex_data f) (hh : heatVortex_data h)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 16 * a * Real.exp t ≤ 1 →
      ∀ R : ℝ, 0 ≤ R →
        |heatVortex_ray f h t - (∫ r in (0 : ℝ)..R, heatVortex_pair f h t r)| ≤
          C * Real.exp (-a * R ^ 2) := by
  obtain ⟨M, hM, hb⟩ := heatVortex_pair_bound hf hh ha
  let q : ℝ → ℝ := fun r => Real.exp (-a * r ^ 2)
  have hq : Integrable q := heatVortex_real_gaussian ha
  have hqn : ∀ r, 0 ≤ q r := fun r => (Real.exp_pos _).le
  let J : ℝ := ∫ r, q r
  have hJ : 0 ≤ J := integral_nonneg hqn
  refine ⟨M * (J + 1), by positivity, fun t ht R hR => ?_⟩
  rw [heatVortex_ray_sub hf hh t hR, ← Real.norm_eq_abs]
  have hi := heatVortex_pair_integrable hf hh t
  let D := M * Real.exp (-a * R ^ 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hpt : ∀ᵐ r ∂(volume.restrict (Ioi R)),
      ‖heatVortex_pair f h t r‖ ≤ D * q r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]
    exact hb t ht r R hR ((le_of_lt hr).trans (le_abs_self _))
  have hqle : (∫ r in Ioi R, q r) ≤ J := by
    exact setIntegral_le_integral hq (ae_of_all _ hqn)
  calc
    _ ≤ ∫ r in Ioi R, ‖heatVortex_pair f h t r‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioi R, D * q r :=
      integral_mono_ae hi.norm.integrableOn (hq.const_mul D).integrableOn hpt
    _ = D * ∫ r in Ioi R, q r := integral_const_mul _ _
    _ ≤ D * (J + 1) :=
      mul_le_mul_of_nonneg_left (hqle.trans (by linarith)) hD
    _ = _ := by unfold D; ring

/-! ### The initial stream function and the two velocity components -/

private def heatVortex_F₀ (g : Cutoff) (x : Plane) : ℝ :=
  1 / 2 * ∫ u in (4 : ℝ)..‖x‖ ^ 2, sqProfile g u

private def heatVortex_v (g : Cutoff) (i : Fin 2) (x : Plane) : ℝ :=
  scaledVortex g 1 1 x i

private def heatVortex_F (g : Cutoff) (t : ℝ) : Plane → ℝ :=
  heatVortex_H (heatVortex_F₀ g) t

private def heatVortex_W (g : Cutoff) (t : ℝ) : Plane → Plane :=
  heatVortex g (Real.exp t)

private lemma heatVortex_F₀_data (g : Cutoff) : heatVortex_data (heatVortex_F₀ g) := by
  constructor
  · exact contDiff_const.mul
      ((contDiff_primitive (contDiff_sqProfile g) 4).comp (contDiff_norm_sq ℝ))
  · intro x hx
    have h : 4 ≤ ‖x‖ ^ 2 := by nlinarith
    unfold heatVortex_F₀
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
      intervalIntegral.integral_zero, mul_zero]
    intro u hu
    rw [uIcc_of_le h] at hu
    exact sqProfile_eq_zero g hu.1

private lemma heatVortex_F₀_rot (g : Cutoff) (θ : ℝ) (x : Plane) :
    heatVortex_F₀ g (rot θ x) = heatVortex_F₀ g x := by
  unfold heatVortex_F₀
  rw [norm_rot]

private lemma heatVortex_F₀_stream (g : Cutoff) (x : Plane) :
    scaledVortex g 1 1 x = perp (gradient (heatVortex_F₀ g) x) := by
  unfold heatVortex_F₀
  rw [gradient_radial (contDiff_sqProfile g) 4, perp_smul]
  rw [scaledVortex_eq_sqProfile g 1 one_pos]
  simp only [one_pow, div_one, one_mul]

private lemma heatVortex_v_data (g : Cutoff) (i : Fin 2) :
    heatVortex_data (heatVortex_v g i) := by
  constructor
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp
      (contDiff_scaledVortex g 1 one_pos)
  · intro x hx
    unfold heatVortex_v
    rw [scaledVortex_of_ge g 1 one_pos (by linarith)]
    rfl

private lemma heatVortex_W_coord (g : Cutoff) (t : ℝ) (x : Plane) (i : Fin 2) :
    heatVortex_W g t x i = heatVortex_H (heatVortex_v g i) t x := by
  let k : Plane → ℝ := fun z => heatVortex_K t (x - z)
  let V : Plane → Plane := scaledVortex g 1 1
  have hk : Continuous k :=
    (heatVortex_K_slice t).continuous.comp (continuous_const.sub continuous_id)
  have hV : Continuous V := (contDiff_scaledVortex g 1 one_pos).continuous
  have hs : HasCompactSupport (fun z => k z • V z) := by
    refine (hasCompactSupport_scaledVortex g 1 one_pos).mono ?_
    intro z hz
    simp only [Function.mem_support] at hz ⊢
    intro he
    apply hz
    change k z • scaledVortex g 1 1 z = 0
    rw [he, smul_zero]
  have hi : Integrable (fun z => k z • V z) :=
    (hk.smul hV).integrable_of_hasCompactSupport hs
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i
  have he : L (∫ z, k z • V z) = ∫ z, L (k z • V z) :=
    (L.integral_comp_comm hi).symm
  rw [heatVortex_W, heatVortex, if_neg (not_le.2 (Real.exp_pos t))]
  change L (∫ z, k z • V z) = ∫ z, k z * V z i
  rw [he]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change L (k z • V z) = k z * V z i
  rw [map_smul]
  rfl

private lemma heatVortex_W_smooth (g : Cutoff) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => heatVortex_W g p.1 p.2) := by
  have h0 := heatVortex_H_smooth (heatVortex_v_data g 0)
  have h1 := heatVortex_H_smooth (heatVortex_v_data g 1)
  have he : (fun p : ℝ × Plane => heatVortex_W g p.1 p.2) =
      fun p => heatVortex_H (heatVortex_v g 0) p.1 p.2 • basisVec 0 +
        heatVortex_H (heatVortex_v g 1) p.1 p.2 • basisVec 1 := by
    funext p
    rw [← heatVortex_W_coord, ← heatVortex_W_coord]
    exact eq_sum_basisVec _
  rw [he]
  exact (h0.smul contDiff_const).add (h1.smul contDiff_const)

private lemma heatVortex_W_slice (g : Cutoff) (t : ℝ) :
    ContDiff ℝ ∞ (heatVortex_W g t) :=
  contDiff_slice (heatVortex_W_smooth g) t

private lemma heatVortex_F_smooth (g : Cutoff) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => heatVortex_F g p.1 p.2) :=
  heatVortex_H_smooth (heatVortex_F₀_data g)

private lemma heatVortex_F_slice (g : Cutoff) (t : ℝ) :
    ContDiff ℝ ∞ (heatVortex_F g t) :=
  contDiff_slice (heatVortex_F_smooth g) t

private lemma heatVortex_W_stream (g : Cutoff) (t : ℝ) (x : Plane) :
    heatVortex_W g t x = perp (gradient (heatVortex_F g t) x) := by
  have h0 : heatVortex_v g 0 =
      fun z => -heatVortex_d 1 (heatVortex_F₀ g) z := by
    funext z
    rw [heatVortex_v, heatVortex_F₀_stream, perp_apply_zero, gradient_apply]
    rfl
  have h1 : heatVortex_v g 1 = heatVortex_d 0 (heatVortex_F₀ g) := by
    funext z
    rw [heatVortex_v, heatVortex_F₀_stream, perp_apply_one, gradient_apply]
    rfl
  have hd : ∀ i : Fin 2, gradient (heatVortex_F g t) x i =
      heatVortex_H (heatVortex_d i (heatVortex_F₀ g)) t x := by
    intro i
    rw [gradient_apply]
    exact congrFun (heatVortex_H_d (heatVortex_F₀_data g) t i) x
  ext i
  fin_cases i
  · change heatVortex_W g t x 0 = perp (gradient (heatVortex_F g t) x) 0
    rw [heatVortex_W_coord, perp_apply_zero, hd, h0]
    unfold heatVortex_H
    simp_rw [mul_neg]
    rw [integral_neg]
  · change heatVortex_W g t x 1 = perp (gradient (heatVortex_F g t) x) 1
    rw [heatVortex_W_coord, perp_apply_one, hd, h1]

private lemma heatVortex_W_divergence (g : Cutoff) (t : ℝ) (x : Plane) :
    divergence (heatVortex_W g t) x = 0 := by
  have he : heatVortex_W g t = fun y => perp (gradient (heatVortex_F g t) y) :=
    funext fun y => heatVortex_W_stream g t y
  rw [he]
  exact divergence_perp_gradient (heatVortex_F_slice g t) x

/-! ### The vector heat equation -/

private lemma heatVortex_laplacian_coord {W : Plane → Plane}
    (hW : ContDiff ℝ ∞ W) (x : Plane) (i : Fin 2) :
    Δ W x i = heatVortex_L (fun y => W y i) x := by
  have hd := hW.differentiable (by simp)
  have h1 : ∀ j : Fin 2, ∀ y,
      fderiv ℝ W y (basisVec j) i = heatVortex_d j (fun z => W z i) y :=
    fun j y => fderiv_apply_coord (hd y) _ _
  have h2 : ∀ j : Fin 2, ContDiff ℝ ∞ (fun y => fderiv ℝ W y (basisVec j)) :=
    fun j => (hW.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h3 : ∀ j : Fin 2,
      fderiv ℝ (fun y => fderiv ℝ W y (basisVec j)) x (basisVec j) i =
        heatVortex_d j (heatVortex_d j (fun y => W y i)) x := by
    intro j
    rw [fderiv_apply_coord ((h2 j).differentiable (by simp) x)]
    simp_rw [h1 j]
    rfl
  rw [laplacian_eq_sum (hW.of_le two_le_infty), Fin.sum_univ_two,
    PiLp.add_apply, h3 0, h3 1]
  rfl

private lemma heatVortex_W_time (g : Cutoff) (t : ℝ) (x : Plane) :
    HasDerivAt (fun u => heatVortex_W g u x)
      (Real.exp t • Δ (heatVortex_W g t) x) t := by
  let W : ℝ × Plane → Plane := fun p => heatVortex_W g p.1 p.2
  have hd : HasDerivAt (fun u => heatVortex_W g u x)
      (fderiv ℝ W (t, x) (1, 0)) t :=
    hasDerivAt_slice ((heatVortex_W_smooth g).differentiable (by simp) (t, x))
  refine hd.congr_deriv ?_
  ext i
  let e := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i
  have h1 : HasDerivAt (fun u => heatVortex_W g u x i)
      (fderiv ℝ W (t, x) (1, 0) i) t :=
    e.hasFDerivAt.comp_hasDerivAt t hd
  have h2 : HasDerivAt (fun u => heatVortex_W g u x i)
      (Real.exp t * heatVortex_H (heatVortex_L (heatVortex_v g i)) t x) t := by
    simp_rw [heatVortex_W_coord]
    exact heatVortex_H_time (heatVortex_v_data g i) t x
  have h3 : Δ (heatVortex_W g t) x i =
      heatVortex_H (heatVortex_L (heatVortex_v g i)) t x := by
    rw [heatVortex_laplacian_coord (heatVortex_W_slice g t)]
    simp_rw [heatVortex_W_coord]
    exact heatVortex_H_L (heatVortex_v_data g i) t x
  rw [PiLp.smul_apply, smul_eq_mul, h3]
  exact h1.unique h2

private lemma heatVortex_heat (g : Cutoff) {s : ℝ} (hs : 0 < s) (x : Plane) :
    deriv (fun u => heatVortex g u x) s = Δ (heatVortex g s) x := by
  have h1 := (heatVortex_W_time g (Real.log s) x).scomp s
    (Real.hasDerivAt_log hs.ne')
  have h2 : HasDerivAt (fun u => heatVortex_W g (Real.log u) x)
      (Δ (heatVortex g s) x) s := by
    simpa only [Function.comp_def, heatVortex_W, Real.exp_log hs,
      smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using h1
  have he : (fun u => heatVortex g u x) =ᶠ[𝓝 s]
      fun u => heatVortex_W g (Real.log u) x := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    rw [heatVortex_W, Real.exp_log (show 0 < u from hu)]
  exact (h2.congr_of_eventuallyEq he).deriv

/-! ### Rotational symmetry -/

private def heatVortex_rotEquiv (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun := rot θ
  invFun := rot (-θ)
  left_inv := rot_neg_rot θ
  right_inv := rot_rot_neg θ
  map_add' := rot_add θ
  map_smul' := rot_smul θ
  norm_map' := norm_rot θ

private lemma heatVortex_integral_rot (θ : ℝ) (f : Plane → ℝ) :
    (∫ z, f (rot θ z)) = ∫ z, f z := by
  let e := heatVortex_rotEquiv θ
  have hm : MeasurePreserving e volume volume := e.measurePreserving
  exact hm.integral_comp e.toHomeomorph.measurableEmbedding f

private lemma heatVortex_F_rot (g : Cutoff) (t θ : ℝ) (x : Plane) :
    heatVortex_F g t (rot θ x) = heatVortex_F g t x := by
  let f : Plane → ℝ := fun z =>
    heatVortex_K t (rot θ x - z) * heatVortex_F₀ g z
  change (∫ z, f z) = ∫ z, heatVortex_K t (x - z) * heatVortex_F₀ g z
  rw [← heatVortex_integral_rot θ f]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change heatVortex_K t (rot θ x - rot θ z) * heatVortex_F₀ g (rot θ z) =
    heatVortex_K t (x - z) * heatVortex_F₀ g z
  rw [← rot_sub, heatVortex_F₀_rot]
  unfold heatVortex_K heatKernel
  rw [norm_rot]

private lemma heatVortex_gradient_rot {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hr : ∀ θ x, f (rot θ x) = f x) (θ : ℝ) (x : Plane) :
    gradient f (rot θ x) = rot θ (gradient f x) := by
  have h := gradient_comp_rot hf θ 0 (rot θ x)
  have he : (fun y => f (rot (-θ) y - 0)) = f := by
    funext y
    rw [sub_zero, hr]
  rw [he, rot_neg_rot, sub_zero] at h
  exact h

private lemma heatVortex_W_rot (g : Cutoff) (t θ : ℝ) (x : Plane) :
    heatVortex_W g t (rot θ x) = rot θ (heatVortex_W g t x) := by
  rw [heatVortex_W_stream, heatVortex_W_stream,
    heatVortex_gradient_rot (heatVortex_F_slice g t) (heatVortex_F_rot g t), rot_perp]

private lemma heatVortex_rot_curve (x : Plane) :
    HasDerivAt (fun θ => rot θ x) (perp x) (0 : ℝ) := by
  have h := hasDerivAt_rot (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) x)
  simpa only [rot_zero, one_smul, add_zero] using h

private lemma heatVortex_W_angular (g : Cutoff) (t : ℝ) (x : Plane) :
    fderiv ℝ (heatVortex_W g t) x (perp x) = perp (heatVortex_W g t x) := by
  have hW := heatVortex_W_slice g t
  have hd : HasDerivAt (fun θ => heatVortex_W g t (rot θ x))
      (fderiv ℝ (heatVortex_W g t) (rot 0 x) (perp x)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun θ => rot θ x)
      (l := heatVortex_W g t)
      (hW.differentiable (by simp) _).hasFDerivAt (heatVortex_rot_curve x)
  rw [rot_zero] at hd
  simp_rw [heatVortex_W_rot] at hd
  exact hd.unique (heatVortex_rot_curve _)

private lemma heatVortex_rot_pi (x : Plane) : rot Real.pi x = -x := by
  rw [rot, Real.cos_pi, Real.sin_pi, neg_one_smul, zero_smul, add_zero]

private lemma heatVortex_gradient_origin {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hr : ∀ θ x, f (rot θ x) = f x) : gradient f 0 = 0 := by
  have he := heatVortex_gradient_rot hf hr Real.pi 0
  rw [rot_zero_vec, heatVortex_rot_pi] at he
  ext i
  have h := congrArg (fun z : Plane => z i) he
  change gradient f 0 i = -gradient f 0 i at h
  change gradient f 0 i = 0
  linarith

private lemma heatVortex_perp_e0 : perp (basisVec 0) = basisVec 1 := by
  ext i
  fin_cases i <;> simp

private lemma heatVortex_gradient_axis {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hr : ∀ θ x, f (rot θ x) = f x) (r : ℝ) :
    gradient f (r • basisVec 0) 1 = 0 := by
  by_cases h : r = 0
  · rw [h, zero_smul, heatVortex_gradient_origin hf hr]
    rfl
  let x : Plane := r • basisVec 0
  have hd : HasDerivAt (fun θ => f (rot θ x))
      (fderiv ℝ f (rot 0 x) (perp x)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun θ => rot θ x) (l := f)
      (hf.differentiable (by simp) _).hasFDerivAt (heatVortex_rot_curve x)
  rw [rot_zero, show (fun θ => f (rot θ x)) = fun _ => f x from
    funext fun θ => hr θ x] at hd
  have he := hd.unique (hasDerivAt_const (0 : ℝ) (f x))
  change fderiv ℝ f (r • basisVec 0) (perp (r • basisVec 0)) = 0 at he
  rw [perp_smul, heatVortex_perp_e0, map_smul, smul_eq_mul] at he
  rw [gradient_apply]
  exact (mul_eq_zero.mp he).resolve_left h

private lemma heatVortex_W_axis (g : Cutoff) (t r : ℝ) :
    heatVortex_W g t (r • basisVec 0) 0 = 0 := by
  rw [heatVortex_W_stream, perp_apply_zero,
    heatVortex_gradient_axis (heatVortex_F_slice g t) (heatVortex_F_rot g t), neg_zero]

private lemma heatVortex_W_origin (g : Cutoff) (t : ℝ) : heatVortex_W g t 0 = 0 := by
  rw [heatVortex_W_stream,
    heatVortex_gradient_origin (heatVortex_F_slice g t) (heatVortex_F_rot g t), perp_zero]

/-- Every point can be obtained by rotating a point of the positive first axis. -/
private lemma heatVortex_exists_rot (x : Plane) :
    ∃ θ : ℝ, rot θ (‖x‖ • basisVec 0) = x := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx, rot_zero]⟩
  have hn := norm_pos_iff.2 hx
  have hb := norm_apply_le x 0
  have h1 : -1 ≤ x 0 / ‖x‖ :=
    (le_div_iff₀ hn).2 (by linarith [(abs_le.1 hb).1])
  have h2 : x 0 / ‖x‖ ≤ 1 :=
    (div_le_iff₀ hn).2 (by linarith [(abs_le.1 hb).2])
  let θ := Real.arccos (x 0 / ‖x‖)
  have hc : Real.cos θ * ‖x‖ = x 0 := by
    unfold θ
    rw [Real.cos_arccos h1 h2, div_mul_cancel₀ _ hn.ne']
  have hs : (Real.sin θ * ‖x‖) ^ 2 = x 1 ^ 2 := by
    linear_combination
      (‖x‖ ^ 2) * Real.sin_sq_add_cos_sq θ + norm_sq_eq x -
        (Real.cos θ * ‖x‖ + x 0) * hc
  have hr : ∀ u : ℝ, Real.cos u * ‖x‖ = x 0 → Real.sin u * ‖x‖ = x 1 →
      rot u (‖x‖ • basisVec 0) = x := by
    intro u hu hv
    ext i
    fin_cases i
    · simp [rot, perp_smul, hu]
    · simp [rot, perp_smul, hv]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with h | h
  · exact ⟨θ, hr θ hc h⟩
  · refine ⟨-θ, hr (-θ) ?_ ?_⟩
    · rw [Real.cos_neg, hc]
    · rw [Real.sin_neg, neg_mul, h, neg_neg]

/-! ### The acceleration of the swirl -/

private def heatVortex_A (g : Cutoff) (t : ℝ) (x : Plane) : Plane :=
  fderiv ℝ (heatVortex_W g t) x (heatVortex_W g t x)

private lemma heatVortex_A_smooth (g : Cutoff) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => heatVortex_A g p.1 p.2) := by
  let W : ℝ × Plane → Plane := fun p => heatVortex_W g p.1 p.2
  have hW : ContDiff ℝ ∞ W := heatVortex_W_smooth g
  have he : (fun p : ℝ × Plane => heatVortex_A g p.1 p.2) =
      fun p => fderiv ℝ W p (0, W p) := by
    funext p
    exact fderiv_slice (hW.differentiable (by simp) (p.1, p.2)) (W p)
  rw [he]
  exact (hW.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const.prodMk hW)

private lemma heatVortex_A_slice (g : Cutoff) (t : ℝ) :
    ContDiff ℝ ∞ (heatVortex_A g t) :=
  contDiff_slice (heatVortex_A_smooth g) t

private lemma heatVortex_W_d_rot (g : Cutoff) (t θ : ℝ) (x v : Plane) :
    fderiv ℝ (heatVortex_W g t) (rot θ x) (rot θ v) =
      rot θ (fderiv ℝ (heatVortex_W g t) x v) := by
  let W := heatVortex_W g t
  let R := rotL θ
  have hW : ContDiff ℝ ∞ W := heatVortex_W_slice g t
  have h1 : HasFDerivAt (fun z => W (R z))
      ((fderiv ℝ W (R x)).comp R) x :=
    HasFDerivAt.comp x (hW.differentiable (by simp) _).hasFDerivAt R.hasFDerivAt
  have h2 : HasFDerivAt (fun z => R (W z))
      (R.comp (fderiv ℝ W x)) x :=
    R.hasFDerivAt.comp x (hW.differentiable (by simp) x).hasFDerivAt
  have he : (fun z => W (R z)) = fun z => R (W z) := by
    funext z
    unfold W R
    rw [rotL_apply, rotL_apply, heatVortex_W_rot]
  rw [he] at h1
  have h3 := congrArg (fun L : Plane →L[ℝ] Plane => L v) (h1.unique h2)
  simpa only [W, R, ContinuousLinearMap.comp_apply, rotL_apply] using h3

private lemma heatVortex_A_rot (g : Cutoff) (t θ : ℝ) (x : Plane) :
    heatVortex_A g t (rot θ x) = rot θ (heatVortex_A g t x) := by
  unfold heatVortex_A
  rw [heatVortex_W_rot, heatVortex_W_d_rot]

private lemma heatVortex_W_d_coord (g : Cutoff) (t : ℝ)
    (x : Plane) (i j : Fin 2) :
    fderiv ℝ (heatVortex_W g t) x (basisVec i) j =
      heatVortex_H (heatVortex_d i (heatVortex_v g j)) t x := by
  have hd := (heatVortex_W_slice g t).differentiable (by simp) x
  rw [fderiv_apply_coord hd]
  have he : (fun y => heatVortex_W g t y j) =
      heatVortex_H (heatVortex_v g j) t :=
    funext fun y => heatVortex_W_coord g t y j
  rw [he]
  exact congrFun (heatVortex_H_d (heatVortex_v_data g j) t i) x

private def heatVortex_b (g : Cutoff) (t r : ℝ) : ℝ :=
  heatVortex_pair (heatVortex_v g 1) (heatVortex_d 1 (heatVortex_v g 0)) t r

private def heatVortex_B (g : Cutoff) (t : ℝ) : ℝ :=
  heatVortex_ray (heatVortex_v g 1) (heatVortex_d 1 (heatVortex_v g 0)) t

private lemma heatVortex_b_cont (g : Cutoff) (t : ℝ) :
    Continuous (heatVortex_b g t) :=
  heatVortex_pair_cont (heatVortex_v_data g 1)
    (heatVortex_d_data (heatVortex_v_data g 0) 1) t

private lemma heatVortex_B_smooth (g : Cutoff) : ContDiff ℝ ∞ (heatVortex_B g) :=
  heatVortex_ray_smooth (heatVortex_v_data g 1)
    (heatVortex_d_data (heatVortex_v_data g 0) 1)

private lemma heatVortex_A_axis_zero (g : Cutoff) (t r : ℝ) :
    heatVortex_A g t (r • basisVec 0) 0 = heatVortex_b g t r := by
  let x : Plane := r • basisVec 0
  have h0 : heatVortex_W g t x 0 = 0 := heatVortex_W_axis g t r
  have he : heatVortex_W g t x =
      heatVortex_W g t x 1 • basisVec 1 := by
    calc
      _ = heatVortex_W g t x 0 • basisVec 0 +
          heatVortex_W g t x 1 • basisVec 1 := eq_sum_basisVec _
      _ = _ := by rw [h0, zero_smul, zero_add]
  change fderiv ℝ (heatVortex_W g t) x (heatVortex_W g t x) 0 =
    heatVortex_b g t r
  rw [he, map_smul, PiLp.smul_apply, smul_eq_mul,
    heatVortex_W_d_coord, heatVortex_W_coord]
  rfl

private lemma heatVortex_A_axis_one (g : Cutoff) (t r : ℝ) :
    heatVortex_A g t (r • basisVec 0) 1 = 0 := by
  by_cases hr : r = 0
  · rw [hr, zero_smul, heatVortex_A, heatVortex_W_origin, map_zero]
    rfl
  let x : Plane := r • basisVec 0
  have h0 : heatVortex_W g t x 0 = 0 := heatVortex_W_axis g t r
  have h1 := heatVortex_W_angular g t x
  have h2 : perp x = r • basisVec 1 := by
    unfold x
    rw [perp_smul, heatVortex_perp_e0]
  rw [h2, map_smul] at h1
  have h3 := congrArg (fun z : Plane => z 1) h1
  change r * fderiv ℝ (heatVortex_W g t) x (basisVec 1) 1 =
    perp (heatVortex_W g t x) 1 at h3
  rw [perp_apply_one, h0] at h3
  have h4 := (mul_eq_zero.mp h3).resolve_left hr
  have he : heatVortex_W g t x =
      heatVortex_W g t x 1 • basisVec 1 := by
    calc
      _ = heatVortex_W g t x 0 • basisVec 0 +
          heatVortex_W g t x 1 • basisVec 1 := eq_sum_basisVec _
      _ = _ := by rw [h0, zero_smul, zero_add]
  change fderiv ℝ (heatVortex_W g t) x (heatVortex_W g t x) 1 = 0
  rw [he, map_smul, PiLp.smul_apply, smul_eq_mul, h4, mul_zero]

/-! ### The pressure

Its value at the origin is the integral of the first component of the
acceleration along the positive first axis. We subtract the integral of the
acceleration along the segment from the origin to `x`. This expression is
smooth at the origin as well.
-/

private def heatVortex_P (g : Cutoff) (t : ℝ) (x : Plane) : ℝ :=
  heatVortex_B g t -
    ∫ u in (0 : ℝ)..1, ⟪heatVortex_A g t (u • x), x⟫_ℝ

private lemma heatVortex_P_smooth (g : Cutoff) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => heatVortex_P g p.1 p.2) := by
  let G : (ℝ × Plane) × ℝ → ℝ :=
    fun p => ⟪heatVortex_A g p.1.1 (p.2 • p.1.2), p.1.2⟫_ℝ
  have hG : ContDiff ℝ ∞ G := by
    have hx : ContDiff ℝ ∞ (fun p : (ℝ × Plane) × ℝ => p.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hp : ContDiff ℝ ∞
        (fun p : (ℝ × Plane) × ℝ => (p.1.1, p.2 • p.1.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul hx)
    exact ((heatVortex_A_smooth g).comp hp).inner ℝ hx
  have hi : ContDiff ℝ ∞
      (fun p : ℝ × Plane => ∫ u in Icc (0 : ℝ) 1, G (p, u)) :=
    heatVortex_compact_smooth isCompact_Icc hG
  have he : (fun p : ℝ × Plane => heatVortex_P g p.1 p.2) =
      fun p => heatVortex_B g p.1 - ∫ u in Icc (0 : ℝ) 1, G (p, u) := by
    funext p
    rw [heatVortex_P, intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc]
  rw [he]
  exact ((heatVortex_B_smooth g).comp contDiff_fst).sub hi

private lemma heatVortex_P_slice (g : Cutoff) (t : ℝ) :
    ContDiff ℝ ∞ (heatVortex_P g t) :=
  contDiff_slice (heatVortex_P_smooth g) t

private lemma heatVortex_P_rot (g : Cutoff) (t θ : ℝ) (x : Plane) :
    heatVortex_P g t (rot θ x) = heatVortex_P g t x := by
  unfold heatVortex_P
  congr 1
  refine intervalIntegral.integral_congr ?_
  intro u _
  change ⟪heatVortex_A g t (u • rot θ x), rot θ x⟫_ℝ = ⟪heatVortex_A g t (u • x), x⟫_ℝ
  rw [← rot_smul, heatVortex_A_rot, inner_rot, rot_neg_rot]

private lemma heatVortex_A_inner_axis (g : Cutoff) (t r u : ℝ) :
    ⟪heatVortex_A g t (u • (r • basisVec 0)), r • basisVec 0⟫_ℝ =
      heatVortex_b g t (u * r) * r := by
  rw [smul_smul, real_inner_smul_right, heatVortex_inner_basis,
    heatVortex_A_axis_zero, mul_comm]

private lemma heatVortex_P_axis (g : Cutoff) (t r : ℝ) :
    heatVortex_P g t (r • basisVec 0) =
      heatVortex_B g t - ∫ v in (0 : ℝ)..r, heatVortex_b g t v := by
  let b := heatVortex_b g t
  let J : ℝ → ℝ := fun z => ∫ v in (0 : ℝ)..z, b v
  have hb : Continuous b := heatVortex_b_cont g t
  have hd : ∀ z, HasDerivAt J (b z) z := fun z =>
    intervalIntegral.integral_hasDerivAt_right
      (hb.intervalIntegrable _ _) (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  have hc : Continuous (fun u : ℝ => b (u * r) * r) :=
    (hb.comp (continuous_id.mul continuous_const)).mul continuous_const
  have hder : ∀ u : ℝ, HasDerivAt (fun v => J (v * r)) (b (u * r) * r) u := by
    intro u
    have hm : HasDerivAt (fun v : ℝ => v * r) r u := by
      simpa using (hasDerivAt_id' u).mul_const r
    exact (hd (u * r)).comp u hm
  have hint : (∫ u in (0 : ℝ)..1, b (u * r) * r) =
      J (1 * r) - J (0 * r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v => J (v * r)) (f' := fun u => b (u * r) * r)
      (fun u _ => hder u) (hc.intervalIntegrable _ _)
  have hzero : J 0 = 0 := intervalIntegral.integral_same
  rw [one_mul, zero_mul, hzero, sub_zero] at hint
  rw [heatVortex_P]
  congr 1
  calc
    _ = ∫ u in (0 : ℝ)..1, b (u * r) * r :=
      intervalIntegral.integral_congr fun u _ => heatVortex_A_inner_axis g t r u
    _ = _ := hint

private lemma heatVortex_P_axis_deriv (g : Cutoff) (t r : ℝ) :
    gradient (heatVortex_P g t) (r • basisVec 0) 0 = -heatVortex_b g t r := by
  have hp := heatVortex_P_slice g t
  have hline : HasDerivAt (fun u : ℝ => u • basisVec 0) (basisVec 0) r := by
    have h := (hasDerivAt_id' r).smul_const (basisVec 0)
    rwa [one_smul] at h
  have h1 : HasDerivAt (fun u => heatVortex_P g t (u • basisVec 0))
      (fderiv ℝ (heatVortex_P g t) (r • basisVec 0) (basisVec 0)) r :=
    HasFDerivAt.comp_hasDerivAt r (f := fun u : ℝ => u • basisVec 0)
      (l := heatVortex_P g t) (hp.differentiable (by simp) _).hasFDerivAt hline
  have hb := heatVortex_b_cont g t
  have h2 : HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, heatVortex_b g t v)
      (heatVortex_b g t r) r :=
    intervalIntegral.integral_hasDerivAt_right
      (hb.intervalIntegrable _ _) (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  have h3 : HasDerivAt (fun u => heatVortex_P g t (u • basisVec 0))
      (-heatVortex_b g t r) r := by
    simp_rw [heatVortex_P_axis]
    exact h2.const_sub (heatVortex_B g t)
  rw [gradient_apply]
  exact h1.unique h3

private lemma heatVortex_A_eq_axis (g : Cutoff) (t r : ℝ) :
    heatVortex_A g t (r • basisVec 0) =
      -gradient (heatVortex_P g t) (r • basisVec 0) := by
  ext i
  fin_cases i
  · change heatVortex_A g t (r • basisVec 0) 0 =
      (-gradient (heatVortex_P g t) (r • basisVec 0)) 0
    rw [PiLp.neg_apply, heatVortex_A_axis_zero, heatVortex_P_axis_deriv, neg_neg]
  · change heatVortex_A g t (r • basisVec 0) 1 =
      (-gradient (heatVortex_P g t) (r • basisVec 0)) 1
    rw [PiLp.neg_apply, heatVortex_A_axis_one,
      heatVortex_gradient_axis (heatVortex_P_slice g t) (heatVortex_P_rot g t), neg_zero]

private lemma heatVortex_A_eq (g : Cutoff) (t : ℝ) (x : Plane) :
    heatVortex_A g t x = -gradient (heatVortex_P g t) x := by
  obtain ⟨θ, hθ⟩ := heatVortex_exists_rot x
  have h := heatVortex_A_eq_axis g t ‖x‖
  calc
    heatVortex_A g t x =
        heatVortex_A g t (rot θ (‖x‖ • basisVec 0)) := by rw [hθ]
    _ = rot θ (heatVortex_A g t (‖x‖ • basisVec 0)) :=
      heatVortex_A_rot g t θ _
    _ = -rot θ (gradient (heatVortex_P g t) (‖x‖ • basisVec 0)) := by
      rw [h, rot_neg]
    _ = -gradient (heatVortex_P g t) (rot θ (‖x‖ • basisVec 0)) := by
      rw [heatVortex_gradient_rot (heatVortex_P_slice g t) (heatVortex_P_rot g t)]
    _ = _ := by rw [hθ]

private lemma heatVortex_P_bound (g : Cutoff) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 16 * a * Real.exp t ≤ 1 →
      ∀ x : Plane, |heatVortex_P g t x| ≤ C * Real.exp (-a * ‖x‖ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := heatVortex_ray_bound (heatVortex_v_data g 1)
    (heatVortex_d_data (heatVortex_v_data g 0) 1) ha
  refine ⟨C, hC, fun t ht x => ?_⟩
  obtain ⟨θ, hθ⟩ := heatVortex_exists_rot x
  have he : heatVortex_P g t x = heatVortex_P g t (‖x‖ • basisVec 0) := by
    calc
      _ = heatVortex_P g t (rot θ (‖x‖ • basisVec 0)) := by rw [hθ]
      _ = _ := heatVortex_P_rot g t θ _
  rw [he, heatVortex_P_axis]
  exact hb t ht ‖x‖ (norm_nonneg x)

/-! ### Returning to physical time -/

private lemma heatVortex_log_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Plane → E} (hf : ContDiff ℝ ∞ (fun p : ℝ × Plane => f p.1 p.2)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => f (Real.log p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  intro p hp
  have hpos : 0 < p.1 := hp.1
  have hlog : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => Real.log z.1) p :=
    (Real.contDiffAt_log.2 hpos.ne').comp p contDiff_fst.contDiffAt
  have hpair : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => (Real.log z.1, z.2)) p :=
    hlog.prodMk contDiff_snd.contDiffAt
  exact (hf.contDiffAt.comp p hpair).contDiffWithinAt

private lemma heatVortex_W_log (g : Cutoff) {s : ℝ} (hs : 0 < s) :
    heatVortex_W g (Real.log s) = heatVortex g s := by
  rw [heatVortex_W, Real.exp_log hs]

private lemma heatVortex_smooth (g : Cutoff) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => heatVortex g p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have h := heatVortex_log_smooth (f := heatVortex_W g) (heatVortex_W_smooth g)
  refine h.congr ?_
  intro p hp
  change heatVortex g p.1 p.2 = heatVortex_W g (Real.log p.1) p.2
  rw [heatVortex_W_log g (show 0 < p.1 from hp.1)]

/-- The structure of the heat flow of a vortex: it is smooth, solves the heat equation, has a stream
function `F`, is again a swirl, and its self-interaction is a gradient. -/
theorem exists_heatVortex_structure (g : Cutoff) :
    ∃ (F P : ℝ → Plane → ℝ) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Plane => heatVortex g z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Plane => F z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Plane => P z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
      (∀ s, 0 < s → ∀ y, deriv (fun σ => heatVortex g σ y) s = Δ (heatVortex g s) y) ∧
      (∀ s, 0 < s → ∀ y, heatVortex g s y = perp (gradient (F s) y)) ∧
      (∀ s, 0 < s → ∀ y,
        fderiv ℝ (heatVortex g s) y (heatVortex g s y) = -gradient (P s) y) ∧
      (∀ s, 0 < s → ∀ y,
        fderiv ℝ (heatVortex g s) y (perp y) = perp (heatVortex g s y)) ∧
      (∀ s, 0 < s → ∀ y, divergence (heatVortex g s) y = 0) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y,
        |F s y| ≤ C * Real.exp (-c * ‖y‖ ^ 2) ∧ |P s y| ≤ C * Real.exp (-c * ‖y‖ ^ 2)) := by
  let a : ℝ := 1 / 16
  have ha : 0 < a := by unfold a; norm_num
  obtain ⟨C₁, hC₁, hF⟩ := heatVortex_H_bound (heatVortex_F₀_data g) ha
  obtain ⟨C₂, hC₂, hP⟩ := heatVortex_P_bound g ha
  let F : ℝ → Plane → ℝ := fun s => heatVortex_F g (Real.log s)
  let P : ℝ → Plane → ℝ := fun s => heatVortex_P g (Real.log s)
  refine ⟨F, P, a, max C₁ C₂, ha, lt_max_of_lt_left hC₁,
    heatVortex_smooth g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact heatVortex_log_smooth (f := heatVortex_F g) (heatVortex_F_smooth g)
  · exact heatVortex_log_smooth (f := heatVortex_P g) (heatVortex_P_smooth g)
  · intro s hs y
    exact heatVortex_heat g hs y
  · intro s hs y
    have h := heatVortex_W_stream g (Real.log s) y
    rw [heatVortex_W_log g hs] at h
    exact h
  · intro s hs y
    have h := heatVortex_A_eq g (Real.log s) y
    unfold heatVortex_A at h
    rw [heatVortex_W_log g hs] at h
    exact h
  · intro s hs y
    have h := heatVortex_W_angular g (Real.log s) y
    rw [heatVortex_W_log g hs] at h
    exact h
  · intro s hs y
    have h := heatVortex_W_divergence g (Real.log s) y
    rw [heatVortex_W_log g hs] at h
    exact h
  · intro s hs y
    have ht : 16 * a * Real.exp (Real.log s) ≤ 1 := by
      rw [Real.exp_log hs.1]
      unfold a
      linarith [hs.2]
    constructor
    · exact (hF (Real.log s) ht y).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.exp_pos _).le)
    · exact (hP (Real.log s) ht y).trans
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.exp_pos _).le)

end NestedVortices
