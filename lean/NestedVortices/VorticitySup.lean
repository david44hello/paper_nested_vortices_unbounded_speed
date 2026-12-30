-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Basic
public import NestedVortices.Nest
public import NestedVortices.Series

/-!
# The maximum of the speed from the energy and the vorticity
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### A radial weight for taking averages -/

lemma vorticitySup_continuous (g : Cutoff) :
    Continuous (fun y : Plane => g.toFun ‖y‖) :=
  g.smooth.continuous.comp continuous_norm

lemma vorticitySup_support (g : Cutoff) :
    HasCompactSupport (fun y : Plane => g.toFun ‖y‖) :=
  hasCompactSupport_of_norm (r := 2) fun y hy => g.eq_zero ‖y‖ hy.le

lemma vorticitySup_integrable_cutoff (g : Cutoff) :
    Integrable (fun y : Plane => g.toFun ‖y‖) :=
  (vorticitySup_continuous g).integrable_of_hasCompactSupport (vorticitySup_support g)

lemma vorticitySup_integrable (g : Cutoff) {f : Plane → ℝ} (hf : Continuous f) :
    Integrable (fun y : Plane => g.toFun ‖y‖ * f y) :=
  ((vorticitySup_continuous g).mul hf).integrable_of_hasCompactSupport
    (vorticitySup_support g).mul_right

/-- The mass of the weight is positive since the weight is one on the unit disc. -/
lemma vorticitySup_mass_pos (g : Cutoff) :
    0 < ∫ y : Plane, g.toFun ‖y‖ := by
  have hμ : 0 < volume.real (Metric.ball (0 : Plane) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Plane) one_pos).ne'
      (measure_ball_lt_top).ne
  calc
    0 < volume.real (Metric.ball (0 : Plane) 1) := hμ
    _ = ∫ _y in Metric.ball (0 : Plane) 1, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ y in Metric.ball (0 : Plane) 1, g.toFun ‖y‖ := by
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy => ?_
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact (g.eq_one ‖y‖ (by linarith)).symm
    _ ≤ ∫ y : Plane, g.toFun ‖y‖ :=
      setIntegral_le_integral (vorticitySup_integrable_cutoff g)
        (ae_of_all _ fun y => g.nonneg ‖y‖)

/-! ### The algebra of the velocity gradient -/

/-- A real linear functional of norm at most one that attains the norm of `v`. -/
lemma vorticitySup_functional (v : Plane) :
    ∃ L : Plane →L[ℝ] ℝ, (∀ z, L z ≤ ‖z‖) ∧ L v = ‖v‖ := by
  let e : Plane := ‖v‖⁻¹ • v
  have he : ‖e‖ ≤ 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹)]
    rcases eq_or_ne ‖v‖ 0 with h | h
    · rw [h, mul_zero]
      exact zero_le_one
    · rw [inv_mul_cancel₀ h]
  refine ⟨innerSL ℝ e, fun z => ?_, ?_⟩
  · change ⟪e, z⟫_ℝ ≤ ‖z‖
    exact (real_inner_le_norm e z).trans (mul_le_of_le_one_left (norm_nonneg z) he)
  · change ⟪‖v‖⁻¹ • v, v⟫_ℝ = ‖v‖
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc]
    rcases eq_or_ne ‖v‖ 0 with h | h
    · simp only [h, mul_zero]
    · rw [inv_mul_cancel₀ h, one_mul]

/-- For a trace-free matrix, the radial and angular derivatives differ by the
vorticity times the angular direction. -/
lemma vorticitySup_decompose {w : Plane → Plane} {z : Plane}
    (h : divergence w z = 0) (y : Plane) :
    fderiv ℝ w z y - perp (fderiv ℝ w z (perp y)) = vorticity w z • perp y := by
  have hd : fderiv ℝ w z (basisVec 1) 1 = -fderiv ℝ w z (basisVec 0) 0 := by
    unfold divergence at h
    linarith
  have hD : ∀ v : Plane, fderiv ℝ w z v =
      v 0 • fderiv ℝ w z (basisVec 0) + v 1 • fderiv ℝ w z (basisVec 1) := by
    intro v
    conv_lhs => rw [eq_sum_basisVec v]
    rw [map_add, map_smul, map_smul]
  rw [hD y, hD (perp y)]
  ext i
  fin_cases i <;> simp [vorticity, hd] <;> ring

/-! ### Cancellation of the angular derivative -/

/-- The angular derivative has zero weighted integral. Indeed, the vector field
`g(|y|) y^⊥` is a compactly supported divergence-free vortex. -/
lemma vorticitySup_angular (g : Cutoff) {w : Plane → Plane} (hw : ContDiff ℝ 1 w)
    (K : Plane →L[ℝ] ℝ) (x : Plane) {t : ℝ} (ht : 0 < t) :
    ∫ y : Plane, g.toFun ‖y‖ * K (fderiv ℝ w (t • y + x) (perp y)) = 0 := by
  let H : Plane → ℝ := fun y => K (w (t • y + x))
  have ha : ContDiff ℝ 1 (fun y : Plane => t • y + x) :=
    (contDiff_id.const_smul t).add contDiff_const
  have hH : ContDiff ℝ 1 H := K.contDiff.comp (hw.comp ha)
  have hv : ContDiff ℝ 1 (scaledVortex g 1 1) :=
    (contDiff_scaledVortex g 1 one_pos).of_le (by simp)
  obtain ⟨P, F, hV⟩ := scaledVortex_compactEuler g 1 (ℓ := 1) one_pos
  have hdiv : ∀ y, divergence (scaledVortex g 1 1) y = 0 :=
    hV.solution.divergence_free 0
  have hs : HasCompactSupport (fun y => H y • scaledVortex g 1 1 y) := by
    refine hasCompactSupport_of_norm (r := 2 * (1 : ℝ)) fun y hy => ?_
    rw [scaledVortex_of_ge g 1 (ℓ := 1) one_pos hy.le, smul_zero]
  have hd : ∀ y : Plane, divergence (fun z => H z • scaledVortex g 1 1 z) y =
      t * (g.toFun ‖y‖ * K (fderiv ℝ w (t • y + x) (perp y))) := by
    intro y
    have h1 : HasFDerivAt (fun z : Plane => t • z + x)
        (t • ContinuousLinearMap.id ℝ Plane) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul t).add_const x
    have h2 : HasFDerivAt (fun z : Plane => w (t • z + x))
        ((fderiv ℝ w (t • y + x)).comp (t • ContinuousLinearMap.id ℝ Plane)) y :=
      HasFDerivAt.comp y ((hw.differentiable (by norm_num)) _).hasFDerivAt h1
    have h3 : HasFDerivAt H
        (K.comp ((fderiv ℝ w (t • y + x)).comp (t • ContinuousLinearMap.id ℝ Plane))) y :=
      K.hasFDerivAt.comp y h2
    rw [divergence_smul h3.differentiableAt (hv.differentiable (by norm_num) y),
      hdiv y, mul_zero, add_zero, h3.fderiv, scaledVortex, one_smul, div_one]
    change K (fderiv ℝ w (t • y + x) (t • (g.toFun ‖y‖ • perp y))) = _
    rw [(fderiv ℝ w (t • y + x)).map_smul, (fderiv ℝ w (t • y + x)).map_smul, K.map_smul,
      K.map_smul]
    rfl
  have hint : ∫ y, divergence (fun z => H z • scaledVortex g 1 1 z) y = 0 :=
    integral_divergence_eq_zero (hH.smul hv) hs
  simp_rw [hd] at hint
  rw [integral_const_mul] at hint
  exact (mul_eq_zero.mp hint).resolve_left ht.ne'

/-! ### Differentiation of the weighted average -/

/-- Differentiation under the integral with the radial weight fixed.
Only continuity of the first derivative of `w` is needed. -/
lemma vorticitySup_hasDerivAt (g : Cutoff) {w : Plane → Plane} (hw : ContDiff ℝ 1 w)
    (L : Plane →L[ℝ] ℝ) (x : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y : Plane, g.toFun ‖y‖ * L (w (s • y + x)))
      (∫ y : Plane, g.toFun ‖y‖ * L (fderiv ℝ w (t • y + x) y)) t := by
  have hm : Continuous (fun z : ℝ × Plane => z.1 • z.2 + x) :=
    (continuous_fst.smul continuous_snd).add continuous_const
  have hc : ∀ s : ℝ, Continuous (fun y : Plane => L (w (s • y + x))) := by
    intro s
    exact L.continuous.comp (hw.continuous.comp (hm.comp (Continuous.prodMk_right s)))
  have hdw : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by norm_num)
  have hd : Continuous (fun z : ℝ × Plane =>
      g.toFun ‖z.2‖ * L (fderiv ℝ w (z.1 • z.2 + x) z.2)) :=
    ((vorticitySup_continuous g).comp continuous_snd).mul
      (L.continuous.comp ((hdw.comp hm).clm_apply continuous_snd))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_closedBall (0 : Plane) 2)).exists_bound_of_continuousOn hd.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Plane))
    (F := fun (s : ℝ) (y : Plane) => g.toFun ‖y‖ * L (w (s • y + x)))
    (F' := fun (s : ℝ) (y : Plane) =>
      g.toFun ‖y‖ * L (fderiv ℝ w (s • y + x) y))
    (x₀ := t) (s := Metric.ball t 1)
    (bound := fun y => (Metric.closedBall (0 : Plane) 2).indicator (fun _ => C) y)
    (Metric.ball_mem_nhds t one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s =>
      (vorticitySup_integrable g (hc s)).aestronglyMeasurable
  · exact vorticitySup_integrable g (hc t)
  · exact (hd.comp (Continuous.prodMk_right t)).aestronglyMeasurable
  · refine ae_of_all _ fun y s hsb => ?_
    by_cases hy : y ∈ Metric.closedBall (0 : Plane) 2
    · rw [indicator_of_mem hy]
      rw [Real.ball_eq_Ioo] at hsb
      exact hC (s, y) ⟨⟨hsb.1.le, hsb.2.le⟩, hy⟩
    · have hny : 2 < ‖y‖ := by simpa using hy
      rw [indicator_of_notMem hy, g.eq_zero ‖y‖ hny.le, zero_mul, norm_zero]
  · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  · refine ae_of_all _ fun y s _ => ?_
    have hline : HasDerivAt (fun u : ℝ => u • y + x) y s := by
      simpa using ((hasDerivAt_id' s).smul_const y).add_const x
    have hws : HasDerivAt (fun u : ℝ => w (u • y + x))
        (fderiv ℝ w (s • y + x) y) s :=
      HasFDerivAt.comp_hasDerivAt s ((hw.differentiable (by norm_num)) _).hasFDerivAt hline
    exact (L.hasFDerivAt.comp_hasDerivAt s hws).const_mul (g.toFun ‖y‖)

/-- A lower bound on the radial derivative of a scalar projection of the average. -/
lemma vorticitySup_deriv_lower (g : Cutoff) {w : Plane → Plane} {W : ℝ}
    (hw : ContDiff ℝ 1 w) (hdiv : ∀ z, divergence w z = 0)
    (hv : ∀ z, |vorticity w z| ≤ W) (L : Plane →L[ℝ] ℝ)
    (hL : ∀ z, L z ≤ ‖z‖) (x : Plane) {t : ℝ} (ht : 0 < t) :
    -(2 * W) * (∫ y : Plane, g.toFun ‖y‖) ≤
      ∫ y : Plane, g.toFun ‖y‖ * L (fderiv ℝ w (t • y + x) y) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans (hv x)
  let K : Plane →L[ℝ] ℝ := L.comp perpL
  have hc : Continuous (fun y : Plane => t • y + x) := by fun_prop
  have hd : Continuous (fun y : Plane => fderiv ℝ w (t • y + x)) :=
    (hw.continuous_fderiv (by norm_num)).comp hc
  have i1 : Integrable (fun y : Plane =>
      g.toFun ‖y‖ * L (fderiv ℝ w (t • y + x) y)) :=
    vorticitySup_integrable g (L.continuous.comp (hd.clm_apply continuous_id))
  have i2 : Integrable (fun y : Plane =>
      g.toFun ‖y‖ * K (fderiv ℝ w (t • y + x) (perp y))) :=
    vorticitySup_integrable g (K.continuous.comp (hd.clm_apply perpL.continuous))
  have hzero : ∫ y : Plane, g.toFun ‖y‖ * K (fderiv ℝ w (t • y + x) (perp y)) = 0 :=
    vorticitySup_angular g hw K x ht
  calc
    -(2 * W) * (∫ y : Plane, g.toFun ‖y‖)
        = ∫ y : Plane, -(2 * W) * g.toFun ‖y‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ y : Plane, (g.toFun ‖y‖ * L (fderiv ℝ w (t • y + x) y)
          - g.toFun ‖y‖ * K (fderiv ℝ w (t • y + x) (perp y))) := by
      refine integral_mono ((vorticitySup_integrable_cutoff g).const_mul _)
        (i1.sub i2) ?_
      intro y
      change -(2 * W) * g.toFun ‖y‖ ≤
        g.toFun ‖y‖ * L (fderiv ℝ w (t • y + x) y)
          - g.toFun ‖y‖ * L (perp (fderiv ℝ w (t • y + x) (perp y)))
      rw [mul_comm (-(2 * W)), ← mul_sub, ← map_sub,
        vorticitySup_decompose (hdiv (t • y + x)) y]
      by_cases hy : 2 < ‖y‖
      · rw [g.eq_zero ‖y‖ hy.le, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (g.nonneg ‖y‖)
      have hneg := hL (-(vorticity w (t • y + x) • perp y))
      rw [map_neg, norm_neg, norm_smul, Real.norm_eq_abs, norm_perp] at hneg
      have hmul : |vorticity w (t • y + x)| * ‖y‖ ≤ W * 2 :=
        mul_le_mul (hv _) (le_of_not_gt hy) (norm_nonneg _) hW
      linarith only [hneg, hmul]
    _ = _ := by rw [integral_sub i1 i2, hzero, sub_zero]

/-- The value at the centre is controlled by the weighted average at radius `r`
and the bound on the vorticity. -/
lemma vorticitySup_compare (g : Cutoff) {w : Plane → Plane} {W : ℝ}
    (hw : ContDiff ℝ 1 w) (hdiv : ∀ z, divergence w z = 0)
    (hv : ∀ z, |vorticity w z| ≤ W) (L : Plane →L[ℝ] ℝ)
    (hL : ∀ z, L z ≤ ‖z‖) (x : Plane) {r : ℝ} (hr : 0 < r) :
    (∫ y : Plane, g.toFun ‖y‖) * L (w x) ≤
      (∫ y : Plane, g.toFun ‖y‖ * L (w (r • y + x)))
        + 2 * ((∫ y : Plane, g.toFun ‖y‖) * (W * r)) := by
  let A : ℝ := ∫ y : Plane, g.toFun ‖y‖
  let M : ℝ → ℝ := fun s => ∫ y : Plane, g.toFun ‖y‖ * L (w (s • y + x))
  let D : ℝ → ℝ := fun s =>
    ∫ y : Plane, g.toFun ‖y‖ * L (fderiv ℝ w (s • y + x) y)
  have hd : ∀ s, HasDerivAt M (D s) s := fun s =>
    vorticitySup_hasDerivAt g hw L x s
  have hM : Differentiable ℝ M := fun s => (hd s).differentiableAt
  have hm0 : M 0 = A * L (w x) := by
    simp only [M, zero_smul, zero_add]
    exact integral_mul_const _ _
  obtain ⟨t, ht, hsec⟩ := exists_deriv_eq_slope M hr hM.continuous.continuousOn
    hM.differentiableOn
  have hq : D t = (M r - M 0) / r := by
    rw [← (hd t).deriv]
    simpa only [slope_def_field, sub_zero] using hsec
  have hlow : -(2 * W) * A ≤ D t :=
    vorticitySup_deriv_lower g hw hdiv hv L hL x ht.1
  rw [hq] at hlow
  have hb := (le_div_iff₀ hr).1 hlow
  rw [hm0] at hb
  change A * L (w x) ≤ M r + 2 * (A * (W * r))
  nlinarith only [hb]

/-! ### The average at positive radius and the energy -/

/-- Translation and dilation in the plane. -/
lemma vorticitySup_change_variables (F : Plane → ℝ) (x : Plane) {r : ℝ} (hr : 0 < r) :
    (∫ y : Plane, F (r • y + x)) = (r ^ 2)⁻¹ * ∫ z : Plane, F z := by
  have hrank : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hs := Measure.integral_comp_smul (volume : Measure Plane)
    (fun z : Plane => F (z + x)) r
  rw [hrank, abs_of_pos (inv_pos.2 (pow_pos hr 2)), smul_eq_mul] at hs
  have ht : (∫ z : Plane, F (z + x)) = ∫ z : Plane, F z := by
    simpa only [sub_neg_eq_add] using
      (integral_sub_right_eq_self (μ := (volume : Measure Plane)) F (-x))
  rw [ht] at hs
  exact hs

/-- Under the change of variables `z = r • y + x`, the weighted energy
is at most `r⁻²` times the energy on the whole plane. -/
lemma vorticitySup_energy (g : Cutoff) {w : Plane → Plane} (hw : Continuous w)
    {B : ℝ} (he : eLpNorm w 2 volume ≤ ENNReal.ofReal B) (hB : 0 ≤ B)
    (x : Plane) {r : ℝ} (hr : 0 < r) :
    (∫ y : Plane, g.toFun ‖y‖ * ‖w (r • y + x)‖ ^ 2) ≤ (B / r) ^ 2 := by
  obtain ⟨hi, hb⟩ := integral_norm_sq_le hB he
  let F : Plane → ℝ := fun z => g.toFun ‖r⁻¹ • (z - x)‖ * ‖w z‖ ^ 2
  have hd : Continuous (fun z : Plane => r⁻¹ • (z - x)) := by fun_prop
  have hc : Continuous F :=
    (g.smooth.continuous.comp hd.norm).mul (hw.norm.pow 2)
  have hF0 : ∀ z, 0 ≤ F z := fun z =>
    mul_nonneg (g.nonneg _) (sq_nonneg _)
  have hFle : ∀ z, F z ≤ ‖w z‖ ^ 2 := fun z =>
    mul_le_of_le_one_left (sq_nonneg _) (g.le_one _)
  have hiF : Integrable F := by
    refine hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hF0 z)]
    exact hFle z
  have hle : (∫ z : Plane, F z) ≤ B ^ 2 := (integral_mono hiF hi hFle).trans hb
  calc
    (∫ y : Plane, g.toFun ‖y‖ * ‖w (r • y + x)‖ ^ 2)
        = ∫ y : Plane, F (r • y + x) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change g.toFun ‖y‖ * ‖w (r • y + x)‖ ^ 2 =
        g.toFun ‖r⁻¹ • (r • y + x - x)‖ * ‖w (r • y + x)‖ ^ 2
      rw [add_sub_cancel_right, inv_smul_smul₀ hr.ne']
    _ = (r ^ 2)⁻¹ * ∫ z : Plane, F z := vorticitySup_change_variables F x hr
    _ ≤ (r ^ 2)⁻¹ * B ^ 2 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (B / r) ^ 2 := by rw [div_pow, div_eq_inv_mul]

/-- Cauchy--Schwarz for the weighted integral, proved by integrating a square. -/
lemma vorticitySup_cauchy (g : Cutoff) {f : Plane → ℝ} (hf : Continuous f)
    (hf0 : ∀ y, 0 ≤ f y) {K : ℝ} (hK : 0 ≤ K)
    (hq : (∫ y : Plane, g.toFun ‖y‖ * f y ^ 2) ≤ K ^ 2) :
    (∫ y : Plane, g.toFun ‖y‖ * f y) ≤
      Real.sqrt (∫ y : Plane, g.toFun ‖y‖) * K := by
  let A : ℝ := ∫ y : Plane, g.toFun ‖y‖
  let I : ℝ := ∫ y : Plane, g.toFun ‖y‖ * f y
  let Q : ℝ := ∫ y : Plane, g.toFun ‖y‖ * f y ^ 2
  have hA : 0 < A := vorticitySup_mass_pos g
  have hI : 0 ≤ I := integral_nonneg fun y => mul_nonneg (g.nonneg _) (hf0 y)
  have i0 : Integrable (fun y : Plane => g.toFun ‖y‖) :=
    vorticitySup_integrable_cutoff g
  have i1 : Integrable (fun y : Plane => g.toFun ‖y‖ * f y) :=
    vorticitySup_integrable g hf
  have i2 : Integrable (fun y : Plane => g.toFun ‖y‖ * f y ^ 2) :=
    vorticitySup_integrable g (hf.pow 2)
  have hpt : ∀ y : Plane, 2 * A * I * (g.toFun ‖y‖ * f y) ≤
      I ^ 2 * g.toFun ‖y‖ + A ^ 2 * (g.toFun ‖y‖ * f y ^ 2) := by
    intro y
    nlinarith only [mul_nonneg (g.nonneg ‖y‖) (sq_nonneg (I - A * f y))]
  have hint : 2 * A * I * I ≤ I ^ 2 * A + A ^ 2 * Q := by
    calc
      2 * A * I * I = ∫ y : Plane, 2 * A * I * (g.toFun ‖y‖ * f y) :=
        (integral_const_mul _ _).symm
      _ ≤ ∫ y : Plane, (I ^ 2 * g.toFun ‖y‖ + A ^ 2 * (g.toFun ‖y‖ * f y ^ 2)) :=
        integral_mono (i1.const_mul (2 * A * I))
          ((i0.const_mul (I ^ 2)).add (i2.const_mul (A ^ 2))) hpt
      _ = I ^ 2 * A + A ^ 2 * Q := by
        rw [integral_add (i0.const_mul _) (i2.const_mul _), integral_const_mul,
          integral_const_mul]
  have hsq : I ^ 2 ≤ A * Q := by
    refine le_of_mul_le_mul_left ?_ hA
    nlinarith only [hint]
  change I ≤ Real.sqrt A * K
  refine (sq_le_sq₀ hI (mul_nonneg (Real.sqrt_nonneg A) hK)).1 ?_
  rw [mul_pow, Real.sq_sqrt hA.le]
  exact hsq.trans (mul_le_mul_of_nonneg_left hq hA.le)

/-- The weighted average of any scalar projection of the field is bounded by
the energy divided by the radius, up to the square root of the mass. -/
lemma vorticitySup_average_le (g : Cutoff) {w : Plane → Plane} (hw : Continuous w)
    {B : ℝ} (he : eLpNorm w 2 volume ≤ ENNReal.ofReal B) (hB : 0 ≤ B)
    (L : Plane →L[ℝ] ℝ) (hL : ∀ z, L z ≤ ‖z‖) (x : Plane) {r : ℝ} (hr : 0 < r) :
    (∫ y : Plane, g.toFun ‖y‖ * L (w (r • y + x))) ≤
      Real.sqrt (∫ y : Plane, g.toFun ‖y‖) * (B / r) := by
  have ha : Continuous (fun y : Plane => r • y + x) := by fun_prop
  have hc : Continuous (fun y : Plane => w (r • y + x)) := hw.comp ha
  calc
    (∫ y : Plane, g.toFun ‖y‖ * L (w (r • y + x)))
        ≤ ∫ y : Plane, g.toFun ‖y‖ * ‖w (r • y + x)‖ := by
      refine integral_mono (vorticitySup_integrable g (L.continuous.comp hc))
        (vorticitySup_integrable g hc.norm) ?_
      exact fun y => mul_le_mul_of_nonneg_left (hL _) (g.nonneg ‖y‖)
    _ ≤ _ := vorticitySup_cauchy g (f := fun y : Plane => ‖w (r • y + x)‖)
      hc.norm (fun y => norm_nonneg _) (div_nonneg hB hr.le)
      (vorticitySup_energy g hw he hB x hr)

/-! ### The supremum bound -/

/-- A divergence-free field with small `L²` norm and bounded vorticity is small. This replaces the
interpolation inequality (5.2) of the paper by an elementary one, with the maximum of the vorticity
in place of its `L⁴` norm. -/
theorem exists_norm_le_of_vorticity :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Plane → Plane) (W B : ℝ), ContDiff ℝ 1 w →
      (∀ x, divergence w x = 0) → (∀ x, |vorticity w x| ≤ W) →
      eLpNorm w 2 volume ≤ ENNReal.ofReal B → 0 ≤ B →
      ∀ r : ℝ, 0 < r → ∀ x, ‖w x‖ ≤ C * (B / r + W * r) := by
  obtain ⟨g⟩ := exists_cutoff
  let A : ℝ := ∫ y : Plane, g.toFun ‖y‖
  have hA : 0 < A := vorticitySup_mass_pos g
  let C : ℝ := max (Real.sqrt A / A) 2
  have hC2 : 2 ≤ C := le_max_right _ _
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hC2
  have hCA : Real.sqrt A ≤ A * C := by
    calc
      Real.sqrt A = A * (Real.sqrt A / A) := by
        rw [div_eq_inv_mul, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
      _ ≤ A * C := mul_le_mul_of_nonneg_left (le_max_left _ _) hA.le
  refine ⟨C, hC, ?_⟩
  intro w W B hw hdiv hv he hB r hr x
  have hW : 0 ≤ W := (abs_nonneg _).trans (hv x)
  obtain ⟨L, hL, hLx⟩ := vorticitySup_functional (w x)
  have h1 : A * L (w x) ≤
      (∫ y : Plane, g.toFun ‖y‖ * L (w (r • y + x))) + 2 * (A * (W * r)) :=
    vorticitySup_compare g hw hdiv hv L hL x hr
  have h2 : (∫ y : Plane, g.toFun ‖y‖ * L (w (r • y + x))) ≤
      Real.sqrt A * (B / r) :=
    vorticitySup_average_le g hw.continuous he hB L hL x hr
  rw [hLx] at h1
  refine le_of_mul_le_mul_left ?_ hA
  calc
    A * ‖w x‖ ≤ Real.sqrt A * (B / r) + 2 * (A * (W * r)) :=
      h1.trans (add_le_add h2 le_rfl)
    _ ≤ A * C * (B / r) + C * (A * (W * r)) :=
      add_le_add (mul_le_mul_of_nonneg_right hCA (div_nonneg hB hr.le))
        (mul_le_mul_of_nonneg_right hC2 (mul_nonneg hA.le (mul_nonneg hW hr.le)))
    _ = A * (C * (B / r + W * r)) := by ring

end NestedVortices
