-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.HeatVortex

/-!
# Bounds for the heat flow of one vortex
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Gaussian estimates -/

set_option synthInstance.maxHeartbeats 400000 in
instance heatVortexBounds_completeSpace : CompleteSpace (Plane →L[ℝ] Plane) :=
  FiniteDimensional.complete ℝ _

lemma heatVortexBounds_continuous_kernel (s : ℝ) : Continuous (heatKernel s) := by
  unfold heatKernel
  fun_prop

/-- Splitting the exponential into two equal factors leaves a heat kernel
at twice the original time. -/
lemma heatVortexBounds_split {s : ℝ} (hs : 0 < s) (h : Plane) :
    heatKernel s h =
      2 * Real.exp (-‖h‖ ^ 2 / (8 * s)) * heatKernel (2 * s) h := by
  have he : -‖h‖ ^ 2 / (4 * s) =
      -‖h‖ ^ 2 / (8 * s) + -‖h‖ ^ 2 / (4 * (2 * s)) := by
    field_simp <;> ring
  have hc : (4 * Real.pi * s)⁻¹ = 2 * (4 * Real.pi * (2 * s))⁻¹ := by
    have hpi := Real.pi_pos
    field_simp <;> ring
  unfold heatKernel
  rw [he, Real.exp_add, hc]
  ring

/-- A pointwise estimate for the first moment of the heat kernel. -/
lemma heatVortexBounds_moment {s : ℝ} (hs : 0 < s) (h : Plane) :
    heatKernel s h * ‖h‖ ≤ 4 * Real.sqrt s * heatKernel (2 * s) h := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hq : ‖h‖ ^ 2 / (8 * s) = (‖h‖ / Real.sqrt s) ^ 2 / 8 := by
    rw [div_pow, Real.sq_sqrt hs.le]
    field_simp <;> ring
  have hlin : ‖h‖ / Real.sqrt s ≤ 2 * Real.exp (‖h‖ ^ 2 / (8 * s)) := by
    rw [hq]
    nlinarith only [Real.add_one_le_exp ((‖h‖ / Real.sqrt s) ^ 2 / 8),
      sq_nonneg (‖h‖ / Real.sqrt s - 2)]
  have hlin' : ‖h‖ ≤ 2 * Real.exp (‖h‖ ^ 2 / (8 * s)) * Real.sqrt s :=
    (div_le_iff₀ hr).1 hlin
  have hexp : Real.exp (-‖h‖ ^ 2 / (8 * s)) * Real.exp (‖h‖ ^ 2 / (8 * s)) = 1 := by
    rw [← Real.exp_add,
      show -‖h‖ ^ 2 / (8 * s) + ‖h‖ ^ 2 / (8 * s) = 0 by ring,
      Real.exp_zero]
  calc
    heatKernel s h * ‖h‖
        ≤ heatKernel s h * (2 * Real.exp (‖h‖ ^ 2 / (8 * s)) * Real.sqrt s) :=
      mul_le_mul_of_nonneg_left hlin' (heatKernel_nonneg hs h)
    _ = 4 * Real.sqrt s * heatKernel (2 * s) h *
        (Real.exp (-‖h‖ ^ 2 / (8 * s)) * Real.exp (‖h‖ ^ 2 / (8 * s))) := by
      rw [heatVortexBounds_split hs h]
      ring
    _ = 4 * Real.sqrt s * heatKernel (2 * s) h := by rw [hexp, mul_one]

/-! ### Bounds for Gaussian averages -/

section Averages

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma heatVortexBounds_weighted_le {s : ℝ} (hs : 0 < s) (h : Plane)
    {v : E} {B : ℝ} (hv : ‖v‖ ≤ B) :
    ‖heatKernel s h • v‖ ≤ B * heatKernel s h := by
  rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg hs h), mul_comm B]
  exact mul_le_mul_of_nonneg_left hv (heatKernel_nonneg hs h)

/-- A bounded continuous field is integrable against a heat kernel. -/
lemma heatVortexBounds_integrable {s : ℝ} (hs : 0 < s) {F : Plane → E}
    (hF : Continuous F) {B : ℝ} (hb : ∀ h, ‖F h‖ ≤ B) :
    Integrable (fun h => heatKernel s h • F h) volume := by
  have hc : Continuous (fun h => heatKernel s h • F h) :=
    (heatVortexBounds_continuous_kernel s).smul hF
  refine ((integrable_heatKernel hs).const_mul B).mono' hc.aestronglyMeasurable ?_
  exact ae_of_all _ fun h => heatVortexBounds_weighted_le hs h (hb h)

/-- Comparison with a multiple of a heat kernel of total mass one. -/
lemma heatVortexBounds_dominated {t : ℝ} (ht : 0 < t) {B : ℝ} (hB : 0 ≤ B)
    {F : Plane → E} (hb : ∀ h, ‖F h‖ ≤ B * heatKernel t h) :
    ‖∫ h, F h‖ ≤ B := by
  by_cases hi : Integrable F volume
  · calc
      ‖∫ h, F h‖ ≤ ∫ h, ‖F h‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ h, B * heatKernel t h :=
        integral_mono hi.norm ((integrable_heatKernel ht).const_mul B) hb
      _ = B := by rw [integral_const_mul, integral_heatKernel ht, mul_one]
  · rw [integral_undef hi, norm_zero]
    exact hB

lemma heatVortexBounds_average_le {s : ℝ} (hs : 0 < s) {B : ℝ} (hB : 0 ≤ B)
    {F : Plane → E} (hb : ∀ h, ‖F h‖ ≤ B) :
    ‖∫ h, heatKernel s h • F h‖ ≤ B := by
  refine heatVortexBounds_dominated hs hB ?_
  exact fun h => heatVortexBounds_weighted_le hs h (hb h)

/-- Subtracting a constant from a Gaussian average. -/
lemma heatVortexBounds_sub {s : ℝ} (hs : 0 < s) {F : Plane → E}
    (hi : Integrable (fun h => heatKernel s h • F h) volume) (a : E) :
    (∫ h, heatKernel s h • F h) - a =
      ∫ h, heatKernel s h • (F h - a) := by
  have ha : Integrable (fun h => heatKernel s h • a) volume :=
    (integrable_heatKernel hs).smul_const a
  simp_rw [smul_sub]
  rw [integral_sub hi ha, integral_smul_const, integral_heatKernel hs, one_smul]

/-- A Gaussian average of a bounded field vanishing on the ball of radius `r`
has an exponentially small norm. -/
lemma heatVortexBounds_tail {s M r a : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hr : 0 ≤ r) (ha : 8 * a ≤ r ^ 2) {F : Plane → E}
    (hb : ∀ h, ‖F h‖ ≤ 2 * M) (hz : ∀ h, ‖h‖ < r → F h = 0) :
    ‖∫ h, heatKernel s h • F h‖ ≤ 4 * M * Real.exp (-a / s) := by
  have hs2 : 0 < 2 * s := by positivity
  refine heatVortexBounds_dominated hs2 (by positivity) ?_
  intro h
  rcases lt_or_ge ‖h‖ r with hh | hh
  · rw [hz h hh, smul_zero, norm_zero]
    exact mul_nonneg (by positivity) (heatKernel_nonneg hs2 h)
  · have hsq : 8 * a ≤ ‖h‖ ^ 2 :=
      ha.trans (pow_le_pow_left₀ hr hh 2)
    have he : -‖h‖ ^ 2 / (8 * s) ≤ -a / s := by
      calc
        -‖h‖ ^ 2 / (8 * s) = (-‖h‖ ^ 2 / 8) / s := by
          field_simp <;> ring
        _ ≤ -a / s := div_le_div_of_nonneg_right (by linarith) hs.le
    have hexp : Real.exp (-‖h‖ ^ 2 / (8 * s)) ≤ Real.exp (-a / s) :=
      Real.exp_le_exp.2 he
    refine (heatVortexBounds_weighted_le hs h (hb h)).trans ?_
    rw [heatVortexBounds_split hs h]
    calc
      2 * M * (2 * Real.exp (-‖h‖ ^ 2 / (8 * s)) * heatKernel (2 * s) h)
          = 4 * M * Real.exp (-‖h‖ ^ 2 / (8 * s)) * heatKernel (2 * s) h := by
        ring
      _ ≤ 4 * M * Real.exp (-a / s) * heatKernel (2 * s) h :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (by positivity)) (heatKernel_nonneg hs2 h)

/-- The tail estimate in the exterior of the disc of radius `11/5`. -/
lemma heatVortexBounds_far_average {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    {y : Plane} (hy : 11 / 5 ≤ ‖y‖) {F : Plane → E}
    (hb : ∀ z, ‖F z‖ ≤ M) (hz : ∀ z, 2 < ‖z‖ → F z = 0) :
    ‖∫ h, heatKernel s h • F (y - h)‖ ≤
      4 * M * Real.exp (-(1 / 1000 : ℝ) * ‖y‖ ^ 2 / s) := by
  have hr : 0 ≤ ‖y‖ / 11 := by positivity
  have ha : 8 * (1 / 1000 * ‖y‖ ^ 2) ≤ (‖y‖ / 11) ^ 2 := by
    nlinarith only [sq_nonneg ‖y‖]
  rw [neg_mul]
  refine heatVortexBounds_tail (F := fun h => F (y - h)) hs hM hr ha ?_ ?_
  · intro h
    linarith [hb (y - h)]
  · intro h hh
    apply hz
    linarith [norm_sub_norm_le y h]

end Averages

/-! ### The unit vortex and its first derivative -/

lemma heatVortexBounds_unit_le (g : Cutoff) (z : Plane) :
    ‖scaledVortex g 1 1 z‖ ≤ 2 := by
  simpa only [mul_one] using
    (norm_scaledVortex_le_two g (A := 1) (ℓ := 1) zero_le_one one_pos z)

lemma heatVortexBounds_exists_bound (g : Cutoff) :
    ∃ M : ℝ, 4 ≤ M ∧ ‖perpL‖ ≤ M ∧
      ∀ z, ‖fderiv ℝ (scaledVortex g 1 1) z‖ ≤ M := by
  have hc : HasCompactSupport (fderiv ℝ (scaledVortex g 1 1)) :=
    (hasCompactSupport_scaledVortex g 1 one_pos).fderiv (𝕜 := ℝ)
  have hd : Continuous (fderiv ℝ (scaledVortex g 1 1)) :=
    (contDiff_scaledVortex g 1 one_pos).continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hd
  refine ⟨max 4 (max ‖perpL‖ B), le_max_left _ _, ?_, ?_⟩
  · exact (le_max_left ‖perpL‖ B).trans (le_max_right _ _)
  · intro z
    exact (hB z).trans ((le_max_right ‖perpL‖ B).trans (le_max_right _ _))

lemma heatVortexBounds_unit_core (g : Cutoff) {z : Plane} (hz : ‖z‖ < 3 / 2) :
    scaledVortex g 1 1 z = perp z ∧
      fderiv ℝ (scaledVortex g 1 1) z = perpL := by
  have hv : ∀ w : Plane, ‖w‖ < 3 / 2 → scaledVortex g 1 1 w = perp w := by
    intro w hw
    have hw' : ‖w‖ ≤ 3 / 2 * (1 : ℝ) := by linarith
    rw [scaledVortex_of_le g 1 one_pos hw', one_smul]
  have he : scaledVortex g 1 1 =ᶠ[𝓝 z] fun w => perpL w := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    exact hv w hw
  refine ⟨hv z hz, ?_⟩
  rw [he.fderiv_eq]
  exact perpL.hasFDerivAt.fderiv

lemma heatVortexBounds_unit_zero (g : Cutoff) (z : Plane) (hz : 2 < ‖z‖) :
    scaledVortex g 1 1 z = 0 := by
  exact scaledVortex_of_ge g 1 one_pos (by linarith)

lemma heatVortexBounds_unit_fderiv_zero (g : Cutoff) (z : Plane) (hz : 2 < ‖z‖) :
    fderiv ℝ (scaledVortex g 1 1) z = 0 := by
  exact fderiv_eq_zero_of_le_norm (contDiff_scaledVortex g 1 one_pos)
    (heatVortexBounds_unit_zero g) hz.le

/-- The derivative bound gives a global Lipschitz estimate. -/
lemma heatVortexBounds_unit_sub_le (g : Cutoff) {M : ℝ}
    (hD : ∀ z, ‖fderiv ℝ (scaledVortex g 1 1) z‖ ≤ M) (y h : Plane) :
    ‖scaledVortex g 1 1 (y - h) - scaledVortex g 1 1 y‖ ≤ M * ‖h‖ := by
  have hd : Differentiable ℝ (scaledVortex g 1 1) :=
    (contDiff_scaledVortex g 1 one_pos).differentiable (by simp)
  have hconv : Convex ℝ (univ : Set Plane) := convex_univ
  have hlip : ∀ x z : Plane,
      ‖scaledVortex g 1 1 x - scaledVortex g 1 1 z‖ ≤ M * ‖x - z‖ := by
    intro x z
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hd w) (fun w _ => hD w) (mem_univ _) (mem_univ _)
  have h1 := hlip (y - h) y
  rw [show y - h - y = -h by abel, norm_neg] at h1
  exact h1

/-! ### Convolution and differentiation -/

/-- The change of variables `z = y - h`. -/
lemma heatVortexBounds_eq (g : Cutoff) {s : ℝ} (hs : 0 < s) (y : Plane) :
    heatVortex g s y = ∫ h, heatKernel s h • scaledVortex g 1 1 (y - h) := by
  rw [heatVortex, if_neg (not_le.2 hs)]
  have he := integral_sub_left_eq_self (μ := (volume : Measure Plane))
    (fun h : Plane => heatKernel s h • scaledVortex g 1 1 (y - h)) y
  simpa only [sub_sub_cancel] using he

lemma heatVortexBounds_integrable_unit (g : Cutoff) {s : ℝ} (hs : 0 < s) (y : Plane) :
    Integrable (fun h => heatKernel s h • scaledVortex g 1 1 (y - h)) volume := by
  have hc : Continuous (fun h : Plane => scaledVortex g 1 1 (y - h)) :=
    (contDiff_scaledVortex g 1 one_pos).continuous.comp
      (continuous_const.sub continuous_id)
  exact heatVortexBounds_integrable hs hc (fun h => heatVortexBounds_unit_le g (y - h))

lemma heatVortexBounds_integrable_fderiv (g : Cutoff) {M : ℝ}
    (hD : ∀ z, ‖fderiv ℝ (scaledVortex g 1 1) z‖ ≤ M)
    {s : ℝ} (hs : 0 < s) (y : Plane) :
    Integrable (fun h => heatKernel s h • fderiv ℝ (scaledVortex g 1 1) (y - h)) volume := by
  have hc : Continuous (fun h : Plane => fderiv ℝ (scaledVortex g 1 1) (y - h)) :=
    ((contDiff_scaledVortex g 1 one_pos).continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)
  exact heatVortexBounds_integrable hs hc (fun h => hD (y - h))

/-- The derivative of the translated integrand with respect to the centre. -/
lemma heatVortexBounds_hasFDerivAt_integrand (g : Cutoff) (s : ℝ) (z h : Plane) :
    HasFDerivAt (fun w : Plane => heatKernel s h • scaledVortex g 1 1 (w - h))
      (heatKernel s h • fderiv ℝ (scaledVortex g 1 1) (z - h)) z := by
  have hd : DifferentiableAt ℝ (scaledVortex g 1 1) (z - h) :=
    (contDiff_scaledVortex g 1 one_pos).differentiable (by simp) _
  have h1 : HasFDerivAt (fun w : Plane => scaledVortex g 1 1 (w - h))
      (fderiv ℝ (scaledVortex g 1 1) (z - h)) z := by
    have h2 := hd.hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const h)
    simpa [Function.comp_def] using h2
  exact h1.const_smul (heatKernel s h)

/-- Differentiation under the integral, using the integrable majorant `M G_s`. -/
lemma heatVortexBounds_fderiv (g : Cutoff) {M : ℝ}
    (hD : ∀ z, ‖fderiv ℝ (scaledVortex g 1 1) z‖ ≤ M)
    {s : ℝ} (hs : 0 < s) (y : Plane) :
    fderiv ℝ (heatVortex g s) y =
      ∫ h, heatKernel s h • fderiv ℝ (scaledVortex g 1 1) (y - h) := by
  have hd : HasFDerivAt
      (fun z : Plane => ∫ h, heatKernel s h • scaledVortex g 1 1 (z - h))
      (∫ h, heatKernel s h • fderiv ℝ (scaledVortex g 1 1) (y - h)) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure Plane))
      (F := fun z h : Plane => heatKernel s h • scaledVortex g 1 1 (z - h))
      (F' := fun z h : Plane =>
        heatKernel s h • fderiv ℝ (scaledVortex g 1 1) (z - h))
      (x₀ := y) (s := Metric.ball y 1)
      (bound := fun h => M * heatKernel s h)
      (Metric.ball_mem_nhds y one_pos) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun z =>
        (heatVortexBounds_integrable_unit g hs z).aestronglyMeasurable
    · exact heatVortexBounds_integrable_unit g hs y
    · exact (heatVortexBounds_integrable_fderiv g hD hs y).aestronglyMeasurable
    · refine ae_of_all _ fun h z _ => ?_
      exact heatVortexBounds_weighted_le hs h (hD (z - h))
    · exact (integrable_heatKernel hs).const_mul M
    · refine ae_of_all _ fun h z _ => ?_
      exact heatVortexBounds_hasFDerivAt_integrand g s z h
  have he : heatVortex g s =
      fun z => ∫ h, heatKernel s h • scaledVortex g 1 1 (z - h) :=
    funext (heatVortexBounds_eq g hs)
  rw [he]
  exact hd.fderiv

/-! ### Bounds on the whole plane -/

lemma heatVortexBounds_global (g : Cutoff) {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ z, ‖fderiv ℝ (scaledVortex g 1 1) z‖ ≤ M)
    {s : ℝ} (hs : 0 < s) (y : Plane) :
    ‖heatVortex g s y‖ ≤ 2 ∧ ‖fderiv ℝ (heatVortex g s) y‖ ≤ M := by
  constructor
  · rw [heatVortexBounds_eq g hs y]
    exact heatVortexBounds_average_le hs (by norm_num : (0 : ℝ) ≤ 2)
      (F := fun h => scaledVortex g 1 1 (y - h))
      (fun h => heatVortexBounds_unit_le g (y - h))
  · rw [heatVortexBounds_fderiv g hD hs y]
    exact heatVortexBounds_average_le hs hM
      (F := fun h => fderiv ℝ (scaledVortex g 1 1) (y - h))
      (fun h => hD (y - h))

/-! ### The rigid core -/

/-- Pairing the two displacements `h` and `-h` cancels the linear part
of the vortex in its rigid core. -/
lemma heatVortexBounds_double_sub (g : Cutoff) {s : ℝ} (hs : 0 < s) (y : Plane) :
    (2 : ℝ) • (heatVortex g s y - perp y) =
      ∫ h, heatKernel s h •
        ((scaledVortex g 1 1 (y - h) + scaledVortex g 1 1 (y + h)) -
          (perp y + perp y)) := by
  have im : Integrable (fun h => heatKernel s h • scaledVortex g 1 1 (y - h)) volume :=
    heatVortexBounds_integrable_unit g hs y
  have cp : Continuous (fun h : Plane => scaledVortex g 1 1 (y + h)) :=
    (contDiff_scaledVortex g 1 one_pos).continuous.comp
      (continuous_const.add continuous_id)
  have ip : Integrable (fun h => heatKernel s h • scaledVortex g 1 1 (y + h)) volume :=
    heatVortexBounds_integrable hs cp (fun h => heatVortexBounds_unit_le g (y + h))
  have hi : Integrable (fun h => heatKernel s h •
      (scaledVortex g 1 1 (y - h) + scaledVortex g 1 1 (y + h))) volume := by
    simp_rw [smul_add]
    exact im.add ip
  have hp : (∫ h, heatKernel s h • scaledVortex g 1 1 (y + h)) =
      heatVortex g s y := by
    rw [heatVortexBounds_eq g hs y]
    have he := integral_sub_left_eq_self (μ := (volume : Measure Plane))
      (fun h : Plane => heatKernel s h • scaledVortex g 1 1 (y - h)) (0 : Plane)
    simpa only [zero_sub, sub_neg_eq_add, heatKernel, norm_neg] using he
  rw [← heatVortexBounds_sub hs hi (perp y + perp y), smul_sub, two_smul, two_smul]
  simp_rw [smul_add]
  rw [integral_add im ip, hp, heatVortexBounds_eq g hs y]

/-- The velocity error in the core. The paired integrand is bounded
independently of the displacement and vanishes for `‖h‖ < 1/10`. -/
lemma heatVortexBounds_core_velocity (g : Cutoff) {M : ℝ} (hM : 4 ≤ M)
    {s : ℝ} (hs : 0 < s) {y : Plane} (hy : ‖y‖ ≤ 7 / 5) :
    ‖heatVortex g s y - perp y‖ ≤
      4 * M * Real.exp (-(1 / 1000 : ℝ) / s) := by
  have hM0 : 0 ≤ M := by linarith
  let F : Plane → Plane := fun h =>
    (scaledVortex g 1 1 (y - h) + scaledVortex g 1 1 (y + h)) -
      (perp y + perp y)
  have hb : ∀ h, ‖F h‖ ≤ 2 * M := by
    intro h
    dsimp only [F]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
    rw [norm_perp]
    linarith [heatVortexBounds_unit_le g (y - h),
      heatVortexBounds_unit_le g (y + h)]
  have hz : ∀ h, ‖h‖ < 1 / 10 → F h = 0 := by
    intro h hh
    have hm : ‖y - h‖ < 3 / 2 := by linarith [norm_sub_le y h]
    have hp : ‖y + h‖ < 3 / 2 := by linarith [norm_add_le y h]
    dsimp only [F]
    rw [(heatVortexBounds_unit_core g hm).1, (heatVortexBounds_unit_core g hp).1,
      perp_sub, perp_add]
    abel
  have hpair : ‖(2 : ℝ) • (heatVortex g s y - perp y)‖ ≤
      4 * M * Real.exp (-(1 / 1000 : ℝ) / s) := by
    rw [heatVortexBounds_double_sub g hs y]
    exact heatVortexBounds_tail (F := F) (r := 1 / 10) (a := 1 / 1000)
      hs hM0 (by norm_num) (by norm_num) hb hz
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hpair
  linarith [norm_nonneg (heatVortex g s y - perp y)]

/-- The derivative error in the core. -/
lemma heatVortexBounds_core_fderiv (g : Cutoff) {M : ℝ} (hM : 0 ≤ M)
    (hp : ‖perpL‖ ≤ M) (hD : ∀ z, ‖fderiv ℝ (scaledVortex g 1 1) z‖ ≤ M)
    {s : ℝ} (hs : 0 < s) {y : Plane} (hy : ‖y‖ ≤ 7 / 5) :
    ‖fderiv ℝ (heatVortex g s) y - perpL‖ ≤
      4 * M * Real.exp (-(1 / 1000 : ℝ) / s) := by
  rw [heatVortexBounds_fderiv g hD hs y,
    heatVortexBounds_sub hs (heatVortexBounds_integrable_fderiv g hD hs y) perpL]
  refine heatVortexBounds_tail
    (F := fun h => fderiv ℝ (scaledVortex g 1 1) (y - h) - perpL)
    (r := 1 / 10) (a := 1 / 1000) hs hM (by norm_num) (by norm_num) ?_ ?_
  · intro h
    refine (norm_sub_le _ _).trans ?_
    linarith [hD (y - h)]
  · intro h hh
    have hz : ‖y - h‖ < 3 / 2 := by linarith [norm_sub_le y h]
    rw [(heatVortexBounds_unit_core g hz).2, sub_self]

/-! ### The exterior of the vortex -/

lemma heatVortexBounds_far (g : Cutoff) {M : ℝ} (hM : 4 ≤ M)
    (hD : ∀ z, ‖fderiv ℝ (scaledVortex g 1 1) z‖ ≤ M)
    {s : ℝ} (hs : 0 < s) {y : Plane} (hy : 11 / 5 ≤ ‖y‖) :
    ‖heatVortex g s y‖ ≤ 4 * M * Real.exp (-(1 / 1000 : ℝ) * ‖y‖ ^ 2 / s) ∧
    ‖fderiv ℝ (heatVortex g s) y‖ ≤
      4 * M * Real.exp (-(1 / 1000 : ℝ) * ‖y‖ ^ 2 / s) := by
  have hM0 : 0 ≤ M := by linarith
  have hv : ∀ z, ‖scaledVortex g 1 1 z‖ ≤ M := fun z =>
    (heatVortexBounds_unit_le g z).trans (by linarith)
  constructor
  · rw [heatVortexBounds_eq g hs y]
    exact heatVortexBounds_far_average (F := scaledVortex g 1 1)
      hs hM0 hy hv (heatVortexBounds_unit_zero g)
  · rw [heatVortexBounds_fderiv g hD hs y]
    exact heatVortexBounds_far_average (F := fderiv ℝ (scaledVortex g 1 1))
      hs hM0 hy hD (heatVortexBounds_unit_fderiv_zero g)

/-! ### Distance to the initial vortex -/

lemma heatVortexBounds_initial (g : Cutoff) {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ z, ‖fderiv ℝ (scaledVortex g 1 1) z‖ ≤ M)
    {s : ℝ} (hs : 0 < s) (y : Plane) :
    ‖heatVortex g s y - scaledVortex g 1 1 y‖ ≤ 4 * M * Real.sqrt s := by
  rw [heatVortexBounds_eq g hs y,
    heatVortexBounds_sub hs (heatVortexBounds_integrable_unit g hs y)
      (scaledVortex g 1 1 y)]
  have hs2 : 0 < 2 * s := by positivity
  refine heatVortexBounds_dominated hs2 (by positivity) ?_
  intro h
  have hv := heatVortexBounds_unit_sub_le g hD y h
  calc
    ‖heatKernel s h • (scaledVortex g 1 1 (y - h) - scaledVortex g 1 1 y)‖
        ≤ M * ‖h‖ * heatKernel s h :=
      heatVortexBounds_weighted_le hs h hv
    _ = M * (heatKernel s h * ‖h‖) := by ring
    _ ≤ M * (4 * Real.sqrt s * heatKernel (2 * s) h) :=
      mul_le_mul_of_nonneg_left (heatVortexBounds_moment hs h) hM
    _ = 4 * M * Real.sqrt s * heatKernel (2 * s) h := by ring

/-- The bounds (5.1) for one vortex, and the distance to the initial vortex. -/
theorem exists_heatVortex_bounds (g : Cutoff) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ s, 0 < s → ∀ y, ‖heatVortex g s y‖ ≤ 2 ∧ ‖fderiv ℝ (heatVortex g s) y‖ ≤ C) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y, ‖y‖ ≤ 7 / 5 →
        ‖heatVortex g s y - perp y‖ ≤ C * Real.exp (-c / s) ∧
        ‖fderiv ℝ (heatVortex g s) y - perpL‖ ≤ C * Real.exp (-c / s)) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y, 11 / 5 ≤ ‖y‖ →
        ‖heatVortex g s y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2 / s) ∧
        ‖fderiv ℝ (heatVortex g s) y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2 / s)) ∧
      (∀ s, 0 < s → ∀ y, ‖heatVortex g s y - scaledVortex g 1 1 y‖ ≤ C * Real.sqrt s) := by
  obtain ⟨M, hM, hp, hD⟩ := heatVortexBounds_exists_bound g
  have hM0 : 0 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  refine ⟨1 / 1000, 4 * M, by norm_num, by positivity, ?_, ?_, ?_, ?_⟩
  · intro s hs y
    obtain ⟨hv, hd⟩ := heatVortexBounds_global g hM0 hD hs y
    exact ⟨hv, hd.trans (by linarith)⟩
  · intro s hs y hy
    exact ⟨heatVortexBounds_core_velocity g hM hs.1 hy,
      heatVortexBounds_core_fderiv g hM0 hp hD hs.1 hy⟩
  · intro s hs y hy
    exact heatVortexBounds_far g hM hD hs.1 hy
  · intro s hs y
    exact heatVortexBounds_initial g hM0 hD hs y

end NestedVortices
