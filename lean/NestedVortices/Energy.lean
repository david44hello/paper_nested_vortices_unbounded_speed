-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.DiscCutoff
public import NestedVortices.SmoothToWeak

/-!
# The energy estimate for the error

The energy balance is localized with the cutoff `g(|x|/R)`. The terms with derivatives of the cutoff
are of order `1/R`, so the localized energy satisfies a differential inequality, and `R → ∞` gives
the estimate of the `L²` norm.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Slices of functions that are smooth for positive times -/

lemma energy_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × Plane → F}
    (hG : ContDiffOn ℝ ∞ G (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t) (x : Plane) :
    ContDiffAt ℝ ∞ G (t, x) :=
  hG.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)

lemma energy_contDiff_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × Plane → F} (hG : ContDiffOn ℝ ∞ G (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun y => G (t, y)) := by
  have hs : ContDiff ℝ ∞ (fun y : Plane => (t, y)) := contDiff_const.prodMk contDiff_id
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (energy_contDiffAt hG ht x).comp x hs.contDiffAt

lemma energy_differentiableAt_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × Plane → F} (hG : ContDiffOn ℝ ∞ G (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (x : Plane) : DifferentiableAt ℝ (fun s => G (s, x)) t :=
  (hasDerivAt_slice ((energy_contDiffAt hG ht x).differentiableAt (by simp))).differentiableAt

/-- Differentiation under the integral for functions that are smooth for positive times. The
logarithm of the time reduces it to the case of all times. -/
lemma energy_hasDerivAt_integral {G : ℝ × Plane → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ioi (0 : ℝ) ×ˢ univ)) {r : ℝ}
    (hr : ∀ t x, r < ‖x‖ → G (t, x) = 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, G (s, x)) (∫ x, deriv (fun s => G (s, x)) t) t := by
  let H : ℝ × Plane → ℝ := fun z => G (Real.exp z.1, z.2)
  have hH : ContDiff ℝ ∞ H := by
    have hφ : ContDiff ℝ ∞ (fun z : ℝ × Plane => (Real.exp z.1, z.2)) :=
      (Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd
    exact hG.comp_contDiff hφ fun z => ⟨Real.exp_pos _, mem_univ _⟩
  have h1 := hasDerivAt_integral_slice hH (r := r) (fun σ x hx => hr _ x hx) (Real.log t)
  have h2 : HasDerivAt (fun s => ∫ x, H (Real.log s, x))
      ((∫ x, deriv (fun σ => H (σ, x)) (Real.log t)) * t⁻¹) t :=
    h1.comp t (Real.hasDerivAt_log ht.ne')
  have h3 : (fun s => ∫ x, G (s, x)) =ᶠ[𝓝 t] fun s => ∫ x, H (Real.log s, x) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp only [H, Real.exp_log (mem_Ioi.1 hs)]
  refine (h2.congr_of_eventuallyEq h3).congr_deriv ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hd : HasDerivAt (fun s => G (s, x)) (deriv (fun s => G (s, x)) t)
      (Real.exp (Real.log t)) := by
    rw [Real.exp_log ht]
    exact (energy_differentiableAt_time hG ht x).hasDerivAt
  have he : HasDerivAt Real.exp t (Real.log t) := by
    have := Real.hasDerivAt_exp (Real.log t)
    rwa [Real.exp_log ht] at this
  have hd' : HasDerivAt (fun σ => H (σ, x)) (deriv (fun s => G (s, x)) t * t) (Real.log t) :=
    hd.comp (Real.log t) he
  change deriv (fun σ => H (σ, x)) (Real.log t) * t⁻¹ = deriv (fun s => G (s, x)) t
  rw [hd'.deriv, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]

/-! ### Integration by parts with a cutoff -/

lemma energy_integrable {φ F : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hF : Continuous F) : Integrable (fun x => φ x * F x) volume :=
  (hφ.mul hF).integrable_of_hasCompactSupport hc.mul_right

lemma energy_integral_parts {φ h : Plane → ℝ} {b : Plane → Plane} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hh : ContDiff ℝ ∞ h) (hb : ContDiff ℝ ∞ b)
    (hdb : ∀ x, divergence b x = 0) :
    ∫ x, φ x * fderiv ℝ h x (b x) = -∫ x, h x * fderiv ℝ φ x (b x) := by
  have h0 := weaklyDivergenceFree_of_smooth hb hdb (fun x => φ x * h x) (hφ.mul hh) hc.mul_right
  have hd : ∀ x, fderiv ℝ (fun x => φ x * h x) x (b x)
      = φ x * fderiv ℝ h x (b x) + h x * fderiv ℝ φ x (b x) := by
    intro x
    have d1 := (hφ.differentiable (by simp) x).hasFDerivAt
    have d2 := (hh.differentiable (by simp) x).hasFDerivAt
    have d3 : HasFDerivAt (fun x => φ x * h x) (φ x • fderiv ℝ h x + h x • fderiv ℝ φ x) x :=
      d1.mul d2
    rw [d3.fderiv]
    rfl
  have i1 : Integrable (fun x => φ x * fderiv ℝ h x (b x)) volume :=
    energy_integrable hφ.continuous hc ((hh.continuous_fderiv (by simp)).clm_apply hb.continuous)
  have hcd : HasCompactSupport fun x => fderiv ℝ φ x (b x) := by
    refine (hc.fderiv (𝕜 := ℝ)).mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h1
    refine hx ?_
    rw [h1]
    rfl
  have i2 : Integrable (fun x => h x * fderiv ℝ φ x (b x)) volume :=
    (hh.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply
      hb.continuous)).integrable_of_hasCompactSupport hcd.mul_left
  rw [integral_congr_ae (ae_of_all _ hd), integral_add i1 i2] at h0
  exact eq_neg_of_add_eq_zero_left h0

lemma energy_integral_second {φ h : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hh : ContDiff ℝ ∞ h) (e : Plane) :
    ∫ x, φ x * fderiv ℝ (fun y => fderiv ℝ h y e) x e
      = ∫ x, h x * fderiv ℝ (fun y => fderiv ℝ φ y e) x e := by
  have hφ1 : ContDiff ℝ ∞ fun y => fderiv ℝ φ y e :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hh1 : ContDiff ℝ ∞ fun y => fderiv ℝ h y e :=
    (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hc1 : HasCompactSupport fun y => fderiv ℝ φ y e := hc.fderiv_apply (𝕜 := ℝ) e
  have hdiv : ∀ x : Plane, divergence (fun _ : Plane => e) x = 0 := by
    intro x
    unfold divergence
    rw [fderiv_const_apply]
    change (0 : ℝ) + 0 = 0
    rw [add_zero]
  have h1 := energy_integral_parts hφ hc hh1 (contDiff_const (c := e)) hdiv
  have h2 := energy_integral_parts hφ1 hc1 hh (contDiff_const (c := e)) hdiv
  have h3 : ∫ x, fderiv ℝ h x e * fderiv ℝ φ x e = ∫ x, fderiv ℝ φ x e * fderiv ℝ h x e :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [h1, h3, h2, neg_neg]

lemma energy_fderiv_norm_sq {v : Plane → Plane} (hv : ContDiff ℝ ∞ v) (x e : Plane) :
    fderiv ℝ (fun y => ‖v y‖ ^ 2) x e = 2 * ⟪v x, fderiv ℝ v x e⟫_ℝ := by
  have h : (fun y => ‖v y‖ ^ 2) = fun y => ⟪v y, v y⟫_ℝ :=
    funext fun y => (real_inner_self_eq_norm_sq _).symm
  have hd := hv.differentiable (by simp) x
  rw [h, fderiv_inner_apply' hd hd, real_inner_comm]
  ring

/-- The second derivatives of the cutoff are of order `1/R²`. -/
lemma energy_exists_second_cutoff_le (g : Cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ (i : Fin 2) (x : Plane),
      |secondPartial i i (discCutoff g R) x| ≤ C / R ^ 2 := by
  have hF := contDiff_discCutoff g one_pos
  have hc := hasCompactSupport_discCutoff g one_pos
  have hG : ∀ i : Fin 2, ContDiff ℝ ∞ fun y => fderiv ℝ (discCutoff g 1) y (basisVec i) :=
    fun i => (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hb : ∀ i : Fin 2, ∃ C, ∀ x, ‖secondPartial i i (discCutoff g 1) x‖ ≤ C := fun i =>
    ((hc.fderiv_apply (𝕜 := ℝ) (basisVec i)).fderiv_apply (𝕜 := ℝ)
      (basisVec i)).exists_bound_of_continuous
        (((hG i).continuous_fderiv (by simp)).clm_apply continuous_const)
  choose C hC using hb
  have hC0 : ∀ i, 0 ≤ C i := fun i => (norm_nonneg _).trans (hC i 0)
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun R hR i x => ?_⟩
  have hCi : C i ≤ ∑ i, C i := Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i)
  let G : Plane → ℝ := fun y => fderiv ℝ (discCutoff g 1) y (basisVec i)
  have h1 : (fun y => fderiv ℝ (discCutoff g R) y (basisVec i)) = fun y => R⁻¹ * G (R⁻¹ • y) := by
    funext y
    have h2 : fderiv ℝ (discCutoff g R) y = R⁻¹ • fderiv ℝ (discCutoff g 1) (R⁻¹ • y) := by
      rw [discCutoff_eq_unit g hR]
      exact fderiv_comp_smul (f := discCutoff g 1) (x := y) R⁻¹
    rw [h2]
    rfl
  have h3 : HasFDerivAt (fun y => G (R⁻¹ • y)) (R⁻¹ • fderiv ℝ G (R⁻¹ • x)) x := by
    have h4 : fderiv ℝ (fun y => G (R⁻¹ • y)) x = R⁻¹ • fderiv ℝ G (R⁻¹ • x) :=
      fderiv_comp_smul (f := G) (x := x) R⁻¹
    rw [← h4]
    exact (((hG i).comp (contDiff_const_smul R⁻¹)).differentiable (by simp) x).hasFDerivAt
  have h5 : HasFDerivAt (fun y => R⁻¹ * G (R⁻¹ • y))
      (R⁻¹ • (R⁻¹ • fderiv ℝ G (R⁻¹ • x))) x := h3.const_smul R⁻¹
  have he : secondPartial i i (discCutoff g R) x
      = R⁻¹ * (R⁻¹ * secondPartial i i (discCutoff g 1) (R⁻¹ • x)) := by
    unfold secondPartial
    rw [h1, h5.fderiv]
    rfl
  have hR' : 0 ≤ R⁻¹ := (inv_pos.2 hR).le
  rw [he, abs_mul, abs_mul, abs_of_nonneg hR']
  calc R⁻¹ * (R⁻¹ * |secondPartial i i (discCutoff g 1) (R⁻¹ • x)|)
      ≤ R⁻¹ * (R⁻¹ * ∑ i, C i) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hR') hR'
        exact (hC i _).trans hCi
    _ = (∑ i, C i) / R ^ 2 := by
        rw [div_eq_mul_inv, ← inv_pow]
        ring

/-- The viscous term of the localized energy balance is at most of order `1/R²`. -/
lemma energy_exists_laplacian_le (g : Cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Plane → Plane, ContDiff ℝ ∞ v →
      Integrable (fun x => ‖v x‖ ^ 2) volume → ∀ R : ℝ, 0 < R →
        ∫ x, discCutoff g R x * ⟪v x, Δ v x⟫_ℝ ≤ C / R ^ 2 * ∫ x, ‖v x‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := energy_exists_second_cutoff_le g
  refine ⟨C, hC0, fun v hv hi R hR => ?_⟩
  have hχ := contDiff_discCutoff g hR
  have hχc := hasCompactSupport_discCutoff g hR
  have hh : ContDiff ℝ ∞ fun x => ‖v x‖ ^ 2 := hv.norm_sq ℝ
  let D : Fin 2 → Plane → Plane := fun i x => fderiv ℝ v x (basisVec i)
  have hD : ∀ i, ContDiff ℝ ∞ (D i) := fun i =>
    (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have iA : ∀ i, Integrable
      (fun x => discCutoff g R x * ⟪v x, fderiv ℝ (D i) x (basisVec i)⟫_ℝ) volume := fun i =>
    energy_integrable hχ.continuous hχc (hv.continuous.inner
      (((hD i).continuous_fderiv (by simp)).clm_apply continuous_const))
  have hterm : ∀ i, ∫ x, discCutoff g R x * ⟪v x, fderiv ℝ (D i) x (basisVec i)⟫_ℝ
      ≤ C / R ^ 2 / 2 * ∫ x, ‖v x‖ ^ 2 := by
    intro i
    have h1 : (fun y => fderiv ℝ (fun x => ‖v x‖ ^ 2) y (basisVec i))
        = fun y => 2 * ⟪v y, D i y⟫_ℝ := funext fun y => energy_fderiv_norm_sq hv y _
    have hpt : ∀ x, discCutoff g R x * ⟪v x, fderiv ℝ (D i) x (basisVec i)⟫_ℝ
        ≤ 1 / 2 * (discCutoff g R x *
          fderiv ℝ (fun y => fderiv ℝ (fun x => ‖v x‖ ^ 2) y (basisVec i)) x (basisVec i)) := by
      intro x
      have h2 : fderiv ℝ (fun y => 2 * ⟪v y, D i y⟫_ℝ) x (basisVec i)
          = 2 * (⟪D i x, D i x⟫_ℝ + ⟪v x, fderiv ℝ (D i) x (basisVec i)⟫_ℝ) := by
        have h3 : HasFDerivAt (fun y => 2 * ⟪v y, D i y⟫_ℝ)
            ((2 : ℝ) • fderiv ℝ (fun y => ⟪v y, D i y⟫_ℝ) x) x :=
          ((hv.inner ℝ (hD i)).differentiable (by simp) x).hasFDerivAt.const_smul (2 : ℝ)
        rw [h3.fderiv]
        change 2 * fderiv ℝ (fun y => ⟪v y, D i y⟫_ℝ) x (basisVec i) = _
        rw [fderiv_inner_apply' (hv.differentiable (by simp) x) ((hD i).differentiable (by simp) x)]
      rw [h1, h2]
      have h4 := mul_nonneg (discCutoff_nonneg g R x) (real_inner_self_nonneg (x := D i x))
      linarith only [h4]
    have hsecond : Continuous fun x =>
        fderiv ℝ (fun y => fderiv ℝ (fun x => ‖v x‖ ^ 2) y (basisVec i)) x (basisVec i) :=
      ((((hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const :
        ContDiff ℝ ∞ fun y => fderiv ℝ (fun x => ‖v x‖ ^ 2) y (basisVec i))).continuous_fderiv
          (by simp)).clm_apply continuous_const
    have hle : ∀ x, ‖v x‖ ^ 2 * fderiv ℝ (fun y => fderiv ℝ (discCutoff g R) y (basisVec i)) x
        (basisVec i) ≤ C / R ^ 2 * ‖v x‖ ^ 2 := by
      intro x
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC R hR i x)) (by positivity)
    have iB : Integrable (fun x => ‖v x‖ ^ 2 *
        fderiv ℝ (fun y => fderiv ℝ (discCutoff g R) y (basisVec i)) x (basisVec i)) volume := by
      have hcc : ContDiff ℝ ∞ fun y => fderiv ℝ (discCutoff g R) y (basisVec i) :=
        (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact (hh.continuous.mul ((hcc.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
          ((hχc.fderiv_apply (𝕜 := ℝ) (basisVec i)).fderiv_apply (𝕜 := ℝ) (basisVec i)).mul_left
    calc ∫ x, discCutoff g R x * ⟪v x, fderiv ℝ (D i) x (basisVec i)⟫_ℝ
        ≤ ∫ x, 1 / 2 * (discCutoff g R x *
          fderiv ℝ (fun y => fderiv ℝ (fun x => ‖v x‖ ^ 2) y (basisVec i)) x (basisVec i)) :=
          integral_mono (iA i) ((energy_integrable hχ.continuous hχc hsecond).const_mul _) hpt
      _ = 1 / 2 * ∫ x, ‖v x‖ ^ 2 *
          fderiv ℝ (fun y => fderiv ℝ (discCutoff g R) y (basisVec i)) x (basisVec i) := by
          rw [integral_const_mul, energy_integral_second hχ hχc hh (basisVec i)]
      _ ≤ 1 / 2 * ∫ x, C / R ^ 2 * ‖v x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (integral_mono iB (hi.const_mul _) hle) (by norm_num)
      _ = C / R ^ 2 / 2 * ∫ x, ‖v x‖ ^ 2 := by
          rw [integral_const_mul]
          ring
  have hsum : ∀ x, discCutoff g R x * ⟪v x, Δ v x⟫_ℝ
      = ∑ i, discCutoff g R x * ⟪v x, fderiv ℝ (D i) x (basisVec i)⟫_ℝ := by
    intro x
    rw [laplacian_eq_sum (hv.of_le two_le_infty) x, inner_sum, Finset.mul_sum]
  rw [integral_congr_ae (ae_of_all _ hsum), integral_finsetSum _ (fun i _ => iA i),
    Fin.sum_univ_two]
  linarith only [hterm 0, hterm 1]

/-! ### The localized energy balance at one time -/

/-- The localized energy. -/
def localEnergy (g : Cutoff) (R : ℝ) (v : Plane → Plane) : ℝ :=
  ∫ x, discCutoff g R x * ‖v x‖ ^ 2

lemma localEnergy_nonneg (g : Cutoff) (R : ℝ) (v : Plane → Plane) : 0 ≤ localEnergy g R v :=
  integral_nonneg fun x => mul_nonneg (discCutoff_nonneg g R x) (sq_nonneg _)

lemma energy_force_le (g : Cutoff) {R : ℝ} (hR : 0 < R) {v E : Plane → Plane} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hv : Continuous v) (hE : Continuous E)
    (hE2 : eLpNorm E 2 volume ≤ ENNReal.ofReal ρ) :
    |∫ x, discCutoff g R x * ⟪v x, E x⟫_ℝ| ≤ Real.sqrt (localEnergy g R v) * ρ := by
  have hχ := (contDiff_discCutoff g hR).continuous
  have hχc := hasCompactSupport_discCutoff g hR
  have hi : Integrable (fun x => discCutoff g R x * ‖v x‖ ^ 2) volume :=
    energy_integrable hχ hχc (hv.norm.pow 2)
  have hsq : ∀ x, ‖discCutoff g R x * ‖v x‖‖ ^ 2 ≤ discCutoff g R x * ‖v x‖ ^ 2 := by
    intro x
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [pow_two]
    exact mul_le_of_le_one_left (discCutoff_nonneg g R x) (discCutoff_le_one g R x)
  have hc1 : Continuous fun x => discCutoff g R x * ‖v x‖ := hχ.mul hv.norm
  have hi2 : Integrable (fun x => ‖discCutoff g R x * ‖v x‖‖ ^ 2) volume := by
    refine hi.mono' (hc1.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq x
  have h1 : eLpNorm (fun x => discCutoff g R x * ‖v x‖) 2 volume
      ≤ ENNReal.ofReal (Real.sqrt (localEnergy g R v)) := by
    refine eLpNorm_two_le hc1.aestronglyMeasurable (Real.sqrt_nonneg _) hi2 ?_
    rw [Real.sq_sqrt (localEnergy_nonneg g R v)]
    exact integral_mono hi2 hi hsq
  have h2 : eLpNorm (fun x => ‖E x‖) 2 volume ≤ ENNReal.ofReal ρ := by
    rw [eLpNorm_norm]
    · exact hE2
    · exact hE.aestronglyMeasurable
  have h3 := abs_integral_mul_le_of_eLpNorm (Real.sqrt_nonneg _) hρ h1 h2
  refine le_trans ?_ ((le_abs_self _).trans h3)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((energy_integrable hχ hχc
    (hv.norm.mul hE.norm)).congr (ae_of_all _ fun x => (mul_assoc _ _ _).symm))
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (discCutoff_nonneg g R x), mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (discCutoff_nonneg g R x)

lemma energy_integral_split {f₁ f₂ f₃ f₄ f₅ : Plane → ℝ} (h₁ : Integrable f₁ volume)
    (h₂ : Integrable f₂ volume) (h₃ : Integrable f₃ volume) (h₄ : Integrable f₄ volume)
    (h₅ : Integrable f₅ volume) :
    ∫ x, (f₁ x - f₂ x - f₃ x - f₄ x - f₅ x)
      = (∫ x, f₁ x) - (∫ x, f₂ x) - (∫ x, f₃ x) - (∫ x, f₄ x) - ∫ x, f₅ x := by
  have h12 : Integrable (fun x => f₁ x - f₂ x) volume := h₁.sub h₂
  have h123 : Integrable (fun x => f₁ x - f₂ x - f₃ x) volume := h12.sub h₃
  have h1234 : Integrable (fun x => f₁ x - f₂ x - f₃ x - f₄ x) volume := h123.sub h₄
  rw [integral_sub h1234 h₅, integral_sub h123 h₄, integral_sub h12 h₃, integral_sub h₁ h₂]

/-- The rate of change of the localized energy at one time. -/
lemma energy_exists_rate (g : Cutoff) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v b A E z : Plane → Plane) (q : Plane → ℝ) (ν C₀ ρ M B D R : ℝ),
      ContDiff ℝ ∞ v → ContDiff ℝ ∞ b → ContDiff ℝ ∞ A → ContDiff ℝ ∞ E → ContDiff ℝ ∞ q →
      0 < ν → 0 ≤ ρ → 0 ≤ M → 0 ≤ B → 1 ≤ R →
      (∀ x, z x = ν • Δ v x - fderiv ℝ v x (b x) - fderiv ℝ A x (v x) - gradient q x - E x) →
      (∀ x, divergence v x = 0) → (∀ x, divergence b x = 0) → (∀ x, ‖b x‖ ≤ M) →
      (∀ x, ‖fderiv ℝ A x‖ ≤ C₀) → eLpNorm v 2 volume ≤ ENNReal.ofReal B →
      |∫ x, q x * fderiv ℝ (discCutoff g R) x (v x)| ≤ D / R →
      eLpNorm E 2 volume ≤ ENNReal.ofReal ρ →
      2 * ∫ x, discCutoff g R x * ⟪v x, z x⟫_ℝ
        ≤ 2 * C₀ * localEnergy g R v + 2 * ρ * Real.sqrt (localEnergy g R v)
          + (K * (ν + M) * B ^ 2 + 2 * D) / R := by
  obtain ⟨C₂, hC₂, hlap⟩ := energy_exists_laplacian_le g
  obtain ⟨C₁, hC₁, hgrad⟩ := exists_norm_fderiv_discCutoff_le g
  refine ⟨2 * C₂ + C₁, by positivity, ?_⟩
  intro v b A E z q ν C₀ ρ M B D R hv hb hA hE hq hν hρ hM hB hR hz hdv hdb hbM hAC hv2 hqD hE2
  have hR0 : 0 < R := one_pos.trans_le hR
  have hχ := contDiff_discCutoff g hR0
  have hχc := hasCompactSupport_discCutoff g hR0
  obtain ⟨hi, hle⟩ := integral_norm_sq_le hB hv2
  have cv := hv.continuous
  have cL : Continuous (Δ v) := by
    rw [show Δ v = fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ v y (basisVec i)) x (basisVec i) from
      funext fun x => laplacian_eq_sum (hv.of_le two_le_infty) x]
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : ContDiff ℝ ∞ fun y => fderiv ℝ v y (basisVec i) :=
      (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have cT : Continuous fun x => fderiv ℝ v x (b x) :=
    (hv.continuous_fderiv (by simp)).clm_apply hb.continuous
  have cA : Continuous fun x => fderiv ℝ A x (v x) :=
    (hA.continuous_fderiv (by simp)).clm_apply cv
  have cQ : Continuous (gradient q) := (contDiff_gradient hq).continuous
  have I : ∀ {F : Plane → Plane}, Continuous F →
      Integrable (fun x => discCutoff g R x * ⟪v x, F x⟫_ℝ) volume := fun hF =>
    energy_integrable hχ.continuous hχc (cv.inner hF)
  -- the five terms
  have hsplit : ∫ x, discCutoff g R x * ⟪v x, z x⟫_ℝ
      = ν * (∫ x, discCutoff g R x * ⟪v x, Δ v x⟫_ℝ)
        - (∫ x, discCutoff g R x * ⟪v x, fderiv ℝ v x (b x)⟫_ℝ)
        - (∫ x, discCutoff g R x * ⟪v x, fderiv ℝ A x (v x)⟫_ℝ)
        - (∫ x, discCutoff g R x * ⟪v x, gradient q x⟫_ℝ)
        - ∫ x, discCutoff g R x * ⟪v x, E x⟫_ℝ := by
    rw [← integral_const_mul, ← energy_integral_split ((I cL).const_mul ν) (I cT) (I cA) (I cQ)
      (I hE.continuous)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change discCutoff g R x * ⟪v x, z x⟫_ℝ
      = ν * (discCutoff g R x * ⟪v x, Δ v x⟫_ℝ)
        - discCutoff g R x * ⟪v x, fderiv ℝ v x (b x)⟫_ℝ
        - discCutoff g R x * ⟪v x, fderiv ℝ A x (v x)⟫_ℝ
        - discCutoff g R x * ⟪v x, gradient q x⟫_ℝ
        - discCutoff g R x * ⟪v x, E x⟫_ℝ
    rw [hz x, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      real_inner_smul_right]
    ring
  have h1 : ∫ x, discCutoff g R x * ⟪v x, Δ v x⟫_ℝ ≤ C₂ * B ^ 2 / R := by
    refine (hlap v hv hi R hR0).trans ?_
    have h2 : C₂ / R ^ 2 ≤ C₂ / R :=
      div_le_div_of_nonneg_left hC₂ hR0 (le_self_pow₀ hR two_ne_zero)
    calc C₂ / R ^ 2 * ∫ x, ‖v x‖ ^ 2 ≤ C₂ / R * B ^ 2 :=
          mul_le_mul h2 hle (integral_nonneg fun x => sq_nonneg _) (by positivity)
      _ = C₂ * B ^ 2 / R := by ring
  have h2 : -(2 * ∫ x, discCutoff g R x * ⟪v x, fderiv ℝ v x (b x)⟫_ℝ) ≤ C₁ * M * B ^ 2 / R := by
    have h3 := energy_integral_parts hχ hχc (hv.norm_sq ℝ) hb hdb
    have h4 : ∫ x, discCutoff g R x * fderiv ℝ (fun y => ‖v y‖ ^ 2) x (b x)
        = 2 * ∫ x, discCutoff g R x * ⟪v x, fderiv ℝ v x (b x)⟫_ℝ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change discCutoff g R x * fderiv ℝ (fun y => ‖v y‖ ^ 2) x (b x)
        = 2 * (discCutoff g R x * ⟪v x, fderiv ℝ v x (b x)⟫_ℝ)
      rw [energy_fderiv_norm_sq hv]
      ring
    rw [← h4, h3, neg_neg]
    have h5 : ‖∫ x, ‖v x‖ ^ 2 * fderiv ℝ (discCutoff g R) x (b x)‖
        ≤ ∫ x, C₁ / R * M * ‖v x‖ ^ 2 := by
      refine norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact ((fderiv ℝ (discCutoff g R) x).le_opNorm (b x)).trans
        (mul_le_mul (hgrad R hR0 x) (hbM x) (norm_nonneg _) (by positivity))
    rw [integral_const_mul, Real.norm_eq_abs] at h5
    calc ∫ x, ‖v x‖ ^ 2 * fderiv ℝ (discCutoff g R) x (b x)
        ≤ C₁ / R * M * ∫ x, ‖v x‖ ^ 2 := (le_abs_self _).trans h5
      _ ≤ C₁ / R * M * B ^ 2 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C₁ * M * B ^ 2 / R := by ring
  have h3 : -(∫ x, discCutoff g R x * ⟪v x, fderiv ℝ A x (v x)⟫_ℝ) ≤ C₀ * localEnergy g R v := by
    unfold localEnergy
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono (I cA).neg ((energy_integrable hχ.continuous hχc
      (cv.norm.pow 2)).const_mul C₀) fun x => ?_
    change -(discCutoff g R x * ⟪v x, fderiv ℝ A x (v x)⟫_ℝ)
      ≤ C₀ * (discCutoff g R x * ‖v x‖ ^ 2)
    have h4 : |⟪v x, fderiv ℝ A x (v x)⟫_ℝ| ≤ C₀ * ‖v x‖ ^ 2 := by
      calc |⟪v x, fderiv ℝ A x (v x)⟫_ℝ| ≤ ‖v x‖ * ‖fderiv ℝ A x (v x)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖v x‖ * (C₀ * ‖v x‖) := mul_le_mul_of_nonneg_left
            (((fderiv ℝ A x).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hAC x) (norm_nonneg _))) (norm_nonneg _)
        _ = C₀ * ‖v x‖ ^ 2 := by ring
    have h5 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h4) (discCutoff_nonneg g R x)
    linarith only [h5]
  have h4 : -(∫ x, discCutoff g R x * ⟪v x, gradient q x⟫_ℝ) ≤ D / R := by
    have h5 := energy_integral_parts hχ hχc hq hv hdv
    have h6 : ∫ x, discCutoff g R x * ⟪v x, gradient q x⟫_ℝ
        = ∫ x, discCutoff g R x * fderiv ℝ q x (v x) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change discCutoff g R x * ⟪v x, gradient q x⟫_ℝ = discCutoff g R x * fderiv ℝ q x (v x)
      rw [fderiv_eq_inner_gradient, real_inner_comm]
    rw [h6, h5, neg_neg]
    exact (le_abs_self _).trans hqD
  have h5 : -(∫ x, discCutoff g R x * ⟪v x, E x⟫_ℝ) ≤ Real.sqrt (localEnergy g R v) * ρ :=
    (neg_le_abs _).trans (energy_force_le g hR0 hρ cv hE.continuous hE2)
  have h6 := mul_le_mul_of_nonneg_left h1 hν.le
  have hextra : 0 ≤ (2 * C₂ * M + C₁ * ν) * B ^ 2 / R := by positivity
  rw [hsplit]
  have hfinal : (((2 * C₂ + C₁) * (ν + M)) * B ^ 2 + 2 * D) / R
      = 2 * (ν * (C₂ * B ^ 2 / R)) + C₁ * M * B ^ 2 / R + 2 * (D / R)
        + (2 * C₂ * M + C₁ * ν) * B ^ 2 / R := by ring
  rw [hfinal]
  linarith only [h2, h3, h4, h5, h6, hextra]

/-! ### The differential inequality -/

lemma energy_ode {T C₀ ρ δ κ : ℝ} (hC₀ : 0 ≤ C₀) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hκ : 0 < κ)
    {f f' : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t) (hd : ∀ t ∈ Ioc 0 T, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioc 0 T, f' t ≤ 2 * C₀ * f t + 2 * ρ * Real.sqrt (f t) + δ)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Ioc 0 T,
      Real.sqrt (f t) ≤ Real.exp (C₀ * t) * (κ + (ρ + δ / (2 * κ)) * t) := by
  let φ : ℝ → ℝ := fun t => Real.sqrt (f t + κ ^ 2)
  let L : ℝ := ρ + δ / (2 * κ)
  have hL : 0 ≤ L := by positivity
  have hpos : ∀ t, 0 < f t + κ ^ 2 := fun t => add_pos_of_nonneg_of_pos (hf0 t) (pow_pos hκ 2)
  have hφsq : ∀ t, φ t ^ 2 = f t + κ ^ 2 := fun t => Real.sq_sqrt (hpos t).le
  have hφκ : ∀ t, κ ≤ φ t := fun t => by
    calc κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq hκ.le).symm
      _ ≤ φ t := Real.sqrt_le_sqrt (le_add_of_nonneg_left (hf0 t))
  have hφ0 : ∀ t, 0 < φ t := fun t => hκ.trans_le (hφκ t)
  have hφf : ∀ t, Real.sqrt (f t) ≤ φ t := fun t =>
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg κ))
  have hφd : ∀ t ∈ Ioc 0 T, HasDerivAt φ (f' t / (2 * φ t)) t := fun t ht =>
    ((hd t ht).add_const (κ ^ 2)).sqrt (hpos t).ne'
  have hφle : ∀ t ∈ Ioc 0 T, f' t / (2 * φ t) ≤ C₀ * φ t + L := by
    intro t ht
    have hp := hφ0 t
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * C₀ * f t ≤ 2 * C₀ * φ t ^ 2 := by
      rw [hφsq]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg κ)) (by positivity)
    have h2 : 2 * ρ * Real.sqrt (f t) ≤ 2 * ρ * φ t :=
      mul_le_mul_of_nonneg_left (hφf t) (by positivity)
    have h3 : δ ≤ δ / (2 * κ) * (2 * φ t) := by
      calc δ = δ / (2 * κ) * (2 * κ) := by field_simp
        _ ≤ δ / (2 * κ) * (2 * φ t) :=
          mul_le_mul_of_nonneg_left (by linarith only [hφκ t]) (by positivity)
    have h4 : (C₀ * φ t + L) * (2 * φ t)
        = 2 * C₀ * φ t ^ 2 + 2 * ρ * φ t + δ / (2 * κ) * (2 * φ t) := by
      simp only [L]
      ring
    rw [h4]
    linarith only [hle t ht, h1, h2, h3]
  let ψ : ℝ → ℝ := fun t => Real.exp (-(C₀ * t)) * φ t - L * t
  have hψd : ∀ t ∈ Ioc 0 T, HasDerivAt ψ
      (Real.exp (-(C₀ * t)) * (f' t / (2 * φ t) - C₀ * φ t) - L) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => Real.exp (-(C₀ * s))) (Real.exp (-(C₀ * t)) * -C₀) t := by
      have h2 : HasDerivAt (fun s : ℝ => -(C₀ * s)) (-C₀) t := by
        have h3 : HasDerivAt (fun s : ℝ => C₀ * s) C₀ t := by
          simpa using (hasDerivAt_id t).const_mul C₀
        exact h3.fun_neg
      exact h2.exp
    have h3 : HasDerivAt (fun s : ℝ => L * s) L t := by
      simpa using (hasDerivAt_id t).const_mul L
    refine ((h1.mul (hφd t ht)).sub h3).congr_deriv ?_
    ring
  have hψ' : ∀ t ∈ Ioc 0 T,
      Real.exp (-(C₀ * t)) * (f' t / (2 * φ t) - C₀ * φ t) - L ≤ 0 := by
    intro t ht
    have h1 : f' t / (2 * φ t) - C₀ * φ t ≤ L := by linarith only [hφle t ht]
    have h2 : Real.exp (-(C₀ * t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hC₀ ht.1.le))
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(C₀ * t))).le
    have h4 := mul_le_mul_of_nonneg_right h2 hL
    linarith only [h3, h4]
  have hanti : AntitoneOn ψ (Ioc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 T)
      (fun t ht => (hψd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hψd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hψd t (interior_subset ht)).deriv]
    exact hψ' t (interior_subset ht)
  intro t ht
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 κ) := by
    have h1 : Tendsto (fun s => f s + κ ^ 2) (𝓝[>] 0) (𝓝 (0 + κ ^ 2)) := h0.add_const _
    have h2 := (Real.continuous_sqrt.tendsto (0 + κ ^ 2)).comp h1
    rwa [zero_add, Real.sqrt_sq hκ.le] at h2
  have hψκ : ψ t ≤ κ := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT ht.1] with s hs
    have h1 : ψ t ≤ ψ s := hanti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2
    have h2 : Real.exp (-(C₀ * s)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hC₀ hs.1.le))
    have h3 : Real.exp (-(C₀ * s)) * φ s ≤ φ s := mul_le_of_le_one_left (hφ0 s).le h2
    have h4 : 0 ≤ L * s := mul_nonneg hL hs.1.le
    have h5 : ψ s = Real.exp (-(C₀ * s)) * φ s - L * s := rfl
    linarith only [h1, h3, h4, h5]
  have h1 : Real.exp (-(C₀ * t)) * φ t ≤ κ + L * t := by
    have h2 : ψ t = Real.exp (-(C₀ * t)) * φ t - L * t := rfl
    linarith only [hψκ, h2]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (C₀ * t)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
  exact (hφf t).trans h2

/-! ### The limits -/

lemma energy_tendsto_zero (g : Cutoff) {R : ℝ} (hR : 0 < R) {w : ℝ → Plane → Plane}
    (hw : ∀ t, 0 < t → Continuous (w t))
    (h0 : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Ioo 0 η, ∀ x, ‖w t x‖ ≤ ε) :
    Tendsto (fun t => localEnergy g R (w t)) (𝓝[>] 0) (𝓝 0) := by
  have hχ := (contDiff_discCutoff g hR).continuous
  have hχc := hasCompactSupport_discCutoff g hR
  let V : ℝ := ∫ x, discCutoff g R x
  have hV : 0 ≤ V := integral_nonneg fun x => discCutoff_nonneg g R x
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hq : 0 < ε / (V + 1) := by positivity
  obtain ⟨η, hη, h⟩ := h0 (Real.sqrt (ε / (V + 1))) (Real.sqrt_pos.2 hq)
  filter_upwards [Ioo_mem_nhdsGT hη] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (localEnergy_nonneg g R _)]
  calc localEnergy g R (w t) ≤ ∫ x, discCutoff g R x * (ε / (V + 1)) := by
        refine integral_mono (energy_integrable hχ hχc ((hw t ht.1).norm.pow 2))
          (energy_integrable hχ hχc continuous_const) fun x => ?_
        refine mul_le_mul_of_nonneg_left ?_ (discCutoff_nonneg g R x)
        calc ‖w t x‖ ^ 2 ≤ Real.sqrt (ε / (V + 1)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (h t ht x) 2
          _ = ε / (V + 1) := Real.sq_sqrt hq.le
    _ = V * (ε / (V + 1)) := integral_mul_const _ _
    _ < (V + 1) * (ε / (V + 1)) := mul_lt_mul_of_pos_right (lt_add_one V) hq
    _ = ε := by field_simp

lemma energy_tendsto_full (g : Cutoff) {v : Plane → Plane} (hv : Continuous v)
    (hi : Integrable (fun x => ‖v x‖ ^ 2) volume) :
    Tendsto (fun n : ℕ => localEnergy g (((n : ℝ) + 1) ^ 2) v) atTop (𝓝 (∫ x, ‖v x‖ ^ 2)) := by
  have hpos : ∀ n : ℕ, 0 < ((n : ℝ) + 1) ^ 2 := fun n => by positivity
  refine tendsto_integral_of_dominated_convergence (fun x => ‖v x‖ ^ 2)
    (fun n => ((contDiff_discCutoff g (hpos n)).continuous.mul
      (hv.norm.pow 2)).aestronglyMeasurable) hi (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (discCutoff_nonneg g _ x) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (discCutoff_le_one g _ x)
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop m] with n hn
    have h1 : ‖x‖ ≤ ((n : ℝ) + 1) ^ 2 := by
      have h2 : (m : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith only [hm, h2, h3]
    rw [discCutoff_eq_one g (hpos n) h1, one_mul]

/-- The energy estimate in the proof of Proposition 5.1. The pressure enters only through its term
in the balance on the disc of radius `R`. -/
theorem energy_estimate (g : Cutoff) {ν T C₀ ρ M B D : ℝ} (hν : 0 < ν) (hT : 0 < T) (hC₀ : 0 ≤ C₀)
    (hρ : 0 ≤ ρ) {w b A E : ℝ → Plane → Plane} {q : ℝ → Plane → ℝ}
    (hw : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => w z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ))
    (hb : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => b z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ))
    (hA : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => A z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ))
    (hq : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => q z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ))
    (hE : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => E z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ))
    (heq : ∀ t ∈ Ioc 0 T, ∀ x, deriv (fun s => w s x) t
      = ν • Δ (w t) x - fderiv ℝ (w t) x (b t x) - fderiv ℝ (A t) x (w t x)
        - gradient (q t) x - E t x)
    (hdw : ∀ t ∈ Ioc 0 T, ∀ x, divergence (w t) x = 0)
    (hdb : ∀ t ∈ Ioc 0 T, ∀ x, divergence (b t) x = 0)
    (hbM : ∀ t ∈ Ioc 0 T, ∀ x, ‖b t x‖ ≤ M)
    (hAC : ∀ t ∈ Ioc 0 T, ∀ x, ‖fderiv ℝ (A t) x‖ ≤ C₀)
    (hw2 : ∀ t ∈ Ioc 0 T, eLpNorm (w t) 2 volume ≤ ENNReal.ofReal B)
    (hqD : ∀ t ∈ Ioc 0 T, ∀ R : ℝ, 1 ≤ R →
      |∫ x, q t x * fderiv ℝ (discCutoff g R) x (w t x)| ≤ D / R)
    (hE2 : ∀ t ∈ Ioc 0 T, eLpNorm (E t) 2 volume ≤ ENNReal.ofReal ρ)
    (h0 : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Ioo 0 η, ∀ x, ‖w t x‖ ≤ ε) :
    ∀ t ∈ Ioc 0 T, eLpNorm (w t) 2 volume ≤ ENNReal.ofReal (ρ * t * Real.exp (C₀ * t)) := by
  obtain ⟨K, hK, hrate⟩ := energy_exists_rate g
  have hTT : T ∈ Ioc 0 T := ⟨hT, le_rfl⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbM T hTT 0)
  have hD : 0 ≤ D := by
    have h1 := (abs_nonneg _).trans (hqD T hTT 1 le_rfl)
    rwa [div_one] at h1
  have hw2' : ∀ t ∈ Ioc 0 T, eLpNorm (w t) 2 volume ≤ ENNReal.ofReal |B| := fun t ht =>
    (hw2 t ht).trans (ENNReal.ofReal_le_ofReal (le_abs_self B))
  have sw : ∀ t, 0 < t → ContDiff ℝ ∞ (w t) := fun t ht => energy_contDiff_slice hw ht
  let K' : ℝ := K * (ν + M) * |B| ^ 2 + 2 * D
  have hK' : 0 ≤ K' := by positivity
  -- the localized energies satisfy the differential inequality
  have hlocal : ∀ R : ℝ, 1 ≤ R → ∀ κ : ℝ, 0 < κ → ∀ t ∈ Ioc 0 T,
      Real.sqrt (localEnergy g R (w t))
        ≤ Real.exp (C₀ * t) * (κ + (ρ + K' / R / (2 * κ)) * t) := by
    intro R hR κ hκ
    have hR0 : 0 < R := one_pos.trans_le hR
    have hχ := contDiff_discCutoff g hR0
    refine energy_ode (f := fun t => localEnergy g R (w t))
      (f' := fun t => 2 * ∫ x, discCutoff g R x * ⟪w t x, deriv (fun s => w s x) t⟫_ℝ)
      hC₀ hρ (by positivity) hκ (fun t => localEnergy_nonneg g R _) (fun t ht => ?_)
      (fun t ht => ?_) (energy_tendsto_zero g hR0 (fun t ht => (sw t ht).continuous) h0)
    · have hG : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => discCutoff g R z.2 * ‖w z.1 z.2‖ ^ 2)
          (Ioi (0 : ℝ) ×ˢ univ) :=
        (hχ.comp contDiff_snd).contDiffOn.mul (hw.norm_sq ℝ)
      have h1 := energy_hasDerivAt_integral hG (r := 2 * R)
        (fun s x hx => by
          change discCutoff g R x * ‖w s x‖ ^ 2 = 0
          rw [discCutoff_eq_zero g hR0 (le_of_lt hx), zero_mul]) ht.1
      refine h1.congr_deriv ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have h2 : HasDerivAt (fun s => w s x) (deriv (fun s => w s x) t) t :=
        (energy_differentiableAt_time hw ht.1 x).hasDerivAt
      have h3 : HasDerivAt (fun s => discCutoff g R x * ‖w s x‖ ^ 2)
          (discCutoff g R x * (2 * ⟪w t x, deriv (fun s => w s x) t⟫_ℝ)) t :=
        h2.norm_sq.const_mul _
      change deriv (fun s => discCutoff g R x * ‖w s x‖ ^ 2) t
        = 2 * (discCutoff g R x * ⟪w t x, deriv (fun s => w s x) t⟫_ℝ)
      rw [h3.deriv]
      ring
    · exact hrate (w t) (b t) (A t) (E t) (fun x => deriv (fun s => w s x) t) (q t) ν C₀ ρ M |B| D R
        (sw t ht.1) (energy_contDiff_slice hb ht.1) (energy_contDiff_slice hA ht.1)
        (energy_contDiff_slice hE ht.1) (energy_contDiff_slice hq ht.1) hν hρ hM (abs_nonneg B) hR
        (heq t ht) (hdw t ht) (hdb t ht) (hbM t ht) (hAC t ht) (hw2' t ht) (hqD t ht R hR)
        (hE2 t ht)
  intro t ht
  obtain ⟨hi, -⟩ := integral_norm_sq_le (abs_nonneg B) (hw2' t ht)
  have hcw := (sw t ht.1).continuous
  refine eLpNorm_two_le hcw.aestronglyMeasurable
    (mul_nonneg (mul_nonneg hρ ht.1.le) (Real.exp_pos _).le) hi ?_
  -- the radius `n²` and the regularization `1/n`
  let N : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hN : ∀ n, 0 < N n := fun n => by positivity
  have hN1 : ∀ n, 1 ≤ N n := fun n => le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hbound : ∀ n : ℕ, localEnergy g (((n : ℝ) + 1) ^ 2) (w t)
      ≤ (Real.exp (C₀ * t) * ((N n)⁻¹ + (ρ + K' / 2 * (N n)⁻¹) * t)) ^ 2 := by
    intro n
    have h1 := hlocal (N n ^ 2) (one_le_pow₀ (hN1 n)) (N n)⁻¹ (inv_pos.2 (hN n)) t ht
    have h2 : K' / N n ^ 2 / (2 * (N n)⁻¹) = K' / 2 * (N n)⁻¹ := by
      have := (hN n).ne'
      field_simp
    rw [h2] at h1
    calc localEnergy g (((n : ℝ) + 1) ^ 2) (w t)
        = Real.sqrt (localEnergy g (N n ^ 2) (w t)) ^ 2 :=
          (Real.sq_sqrt (localEnergy_nonneg g _ _)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hNlim : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [one_div] using h1
  have hright : Tendsto (fun n : ℕ =>
      (Real.exp (C₀ * t) * ((N n)⁻¹ + (ρ + K' / 2 * (N n)⁻¹) * t)) ^ 2) atTop
      (𝓝 ((ρ * t * Real.exp (C₀ * t)) ^ 2)) := by
    have h1 := (((hNlim.add (((hNlim.const_mul (K' / 2)).const_add ρ).mul_const t)).const_mul
      (Real.exp (C₀ * t))).pow 2)
    have h2 : (Real.exp (C₀ * t) * (0 + (ρ + K' / 2 * 0) * t)) ^ 2
        = (ρ * t * Real.exp (C₀ * t)) ^ 2 := by ring
    rwa [h2] at h1
  exact le_of_tendsto_of_tendsto' (energy_tendsto_full g hcw hi) hright hbound

end NestedVortices
