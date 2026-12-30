-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Potential
public import NestedVortices.SmoothToWeak
public import NestedVortices.Series
public import NestedVortices.DiscCutoff

/-!
# The canonical pressure in the energy balance with a cutoff
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices


/-! ### The cutoff and the test function of mean zero -/

lemma pressureTail_contDiff_cutoff (g : Cutoff) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (discCutoff g R) := by
  have he : discCutoff g R =
      fun x : Plane => sqProfile g (‖x‖ ^ 2 / R ^ 2) :=
    funext fun x => (sqProfile_norm_sq g x hR).symm
  rw [he]
  exact (contDiff_sqProfile g).comp ((contDiff_norm_sq ℝ).div_const (R ^ 2))

lemma pressureTail_cutoff_zero (g : Cutoff) {R : ℝ} (hR : 0 < R) :
    ∀ x : Plane, 2 * R < ‖x‖ → discCutoff g R x = 0 := by
  intro x hx
  exact g.eq_zero _ ((le_div_iff₀ hR).2 hx.le)

lemma pressureTail_cutoff_scale (g : Cutoff) {R : ℝ} (hR : 0 < R) :
    discCutoff g R = fun x : Plane => discCutoff g 1 (R⁻¹ • x) := by
  funext x
  unfold discCutoff
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le, div_one, div_eq_inv_mul]

/-- A uniform bound on the derivative of the cutoff after rescaling. -/
lemma pressureTail_cutoff_bound (g : Cutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∀ x : Plane,
      ‖fderiv ℝ (discCutoff g R) x‖ ≤ K / R := by
  have hc : ContDiff ℝ ∞ (discCutoff g 1) :=
    pressureTail_contDiff_cutoff g one_pos
  have hs : HasCompactSupport (discCutoff g 1) :=
    hasCompactSupport_of_norm (pressureTail_cutoff_zero g one_pos)
  obtain ⟨K, hK⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hc.continuous_fderiv (by simp))
  refine ⟨max K 1, lt_max_of_lt_right one_pos, ?_⟩
  intro R hR x
  have hd : fderiv ℝ (fun y : Plane => discCutoff g 1 (R⁻¹ • y)) x =
      R⁻¹ • fderiv ℝ (discCutoff g 1) (R⁻¹ • x) :=
    fderiv_comp_smul R⁻¹
  rw [pressureTail_cutoff_scale g hR, hd, norm_smul,
    Real.norm_of_nonneg (inv_pos.2 hR).le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((hK (R⁻¹ • x)).trans (le_max_left K 1)) (inv_pos.2 hR).le

/-- The derivative of the cutoff in a divergence-free direction is a smooth
test function of mean zero. -/
lemma pressureTail_test (g : Cutoff) {R : ℝ} (hR : 0 < R)
    {w : Plane → Plane} (hw : ContDiff ℝ ∞ w) (hd : ∀ x, divergence w x = 0) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ (discCutoff g R) x (w x)) ∧
      (∀ x, 2 * R < ‖x‖ → fderiv ℝ (discCutoff g R) x (w x) = 0) ∧
      (∫ x, fderiv ℝ (discCutoff g R) x (w x)) = 0 := by
  have hc := pressureTail_contDiff_cutoff g hR
  have hz := pressureTail_cutoff_zero g hR
  have hs : HasCompactSupport (discCutoff g R) :=
    hasCompactSupport_of_norm hz
  refine ⟨(hc.fderiv_right (m := ∞) (by simp)).clm_apply hw, ?_, ?_⟩
  · intro x hx
    rw [fderiv_eq_zero_of_le_norm hc hz hx.le] <;> rfl
  · exact weaklyDivergenceFree_of_smooth hw hd (discCutoff g R) hc hs

/-! ### Dilation of integrals and derivatives -/

lemma pressureTail_integral_smul (F : Plane → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x : Plane, F (r • x)) = (r ^ 2)⁻¹ * ∫ x, F x := by
  have hrank : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have h := Measure.integral_comp_smul (volume : Measure Plane) F r
  rw [hrank, abs_of_pos (inv_pos.2 (pow_pos hr 2)), smul_eq_mul] at h
  exact h

lemma pressureTail_integral_inv_smul (F : Plane → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x : Plane, F (r⁻¹ • x)) = r ^ 2 * ∫ x, F x := by
  have h := pressureTail_integral_smul F (inv_pos.2 hr)
  rw [inv_pow, inv_inv] at h
  exact h

/-- Dilation by a positive scalar preserves integrability.

We apply the change of variables to the norm plus the indicator of the unit
ball. The resulting integral is strictly positive, so its integrand is
integrable even with the convention for undefined Bochner integrals. -/
lemma pressureTail_integrable_smul {F : Plane → ℝ} (hc : Continuous F)
    (hi : Integrable F volume) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Plane => F (r • x)) volume := by
  let s : Set Plane := Metric.ball (0 : Plane) 1
  let G : Plane → ℝ := s.indicator (fun _ => (1 : ℝ))
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hG : Integrable G volume := by
    dsimp only [G]
    exact (integrable_indicator_iff hs).2
      (integrableOn_const (measure_ball_lt_top).ne)
  have hG0 : ∀ x, 0 ≤ G x := by
    intro x
    dsimp only [G]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact zero_le_one
    · rw [indicator_of_notMem hx]
  have hGpos : 0 < (∫ x, G x) := by
    dsimp only [G]
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : Plane) one_pos).ne'
      (measure_ball_lt_top).ne
  have hnorm : 0 ≤ (∫ x, ‖F x‖) :=
    integral_nonneg fun x => norm_nonneg _
  have hpos : 0 < (∫ x : Plane, (‖F (r • x)‖ + G (r • x))) := by
    calc
      0 < (r ^ 2)⁻¹ * (∫ y, (‖F y‖ + G y)) := by
        rw [integral_add hi.norm hG]
        exact mul_pos (inv_pos.2 (pow_pos hr 2))
          (add_pos_of_nonneg_of_pos hnorm hGpos)
      _ = (∫ x : Plane, (‖F (r • x)‖ + G (r • x))) :=
        (pressureTail_integral_smul (fun y => ‖F y‖ + G y) hr).symm
  have hsum : Integrable (fun x : Plane => ‖F (r • x)‖ + G (r • x)) volume := by
    by_contra hn
    exact hpos.ne' (integral_undef hn)
  have hsc : Continuous (fun x : Plane => F (r • x)) :=
    hc.comp (continuous_const_smul r)
  refine hsum.mono' hsc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  exact le_add_of_nonneg_right (hG0 (r • x))

lemma pressureTail_fderiv_scale {F : Plane → ℝ} (hF : ContDiff ℝ ∞ F)
    (a b : ℝ) (x : Plane) :
    fderiv ℝ (fun y : Plane => a * F (b • y)) x =
      (a * b) • fderiv ℝ F (b • x) := by
  have hc : ContDiff ℝ ∞ (fun y : Plane => F (b • y)) :=
    hF.comp (contDiff_const_smul b)
  have hd : HasFDerivAt (fun y : Plane => a * F (b • y))
      (a • fderiv ℝ (fun y : Plane => F (b • y)) x) x :=
    (hc.differentiable (by simp) x).hasFDerivAt.const_smul a
  have he : fderiv ℝ (fun y : Plane => F (b • y)) x =
      b • fderiv ℝ F (b • x) :=
    fderiv_comp_smul b
  rw [hd.fderiv, he, smul_smul]

lemma pressureTail_continuous_secondPartial {N : Plane → ℝ} (hN : ContDiff ℝ ∞ N)
    (i j : Fin 2) : Continuous (secondPartial i j N) := by
  have h : ContDiff ℝ ∞ (fun y => fderiv ℝ N y (basisVec j)) :=
    (hN.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The two derivatives cancel the factor `R²` in the rescaled potential. -/
lemma pressureTail_secondPartial_scale {N : Plane → ℝ} (hN : ContDiff ℝ ∞ N)
    {R : ℝ} (hR : 0 < R) (i j : Fin 2) (x : Plane) :
    secondPartial i j (fun y : Plane => R ^ 2 * N (R⁻¹ • y)) x =
      secondPartial i j N (R⁻¹ • x) := by
  let F : Plane → ℝ := fun y => fderiv ℝ N y (basisVec j)
  have hF : ContDiff ℝ ∞ F :=
    (hN.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have he : (fun y : Plane =>
      fderiv ℝ (fun z : Plane => R ^ 2 * N (R⁻¹ • z)) y (basisVec j)) =
      fun y : Plane => (R ^ 2 * R⁻¹) * F (R⁻¹ • y) := by
    funext y
    rw [pressureTail_fderiv_scale hN (R ^ 2) R⁻¹ y] <;> rfl
  have hcancel : R ^ 2 * R⁻¹ * R⁻¹ = 1 := by
    rw [mul_assoc, ← pow_two, inv_pow, mul_inv_cancel₀ (pow_pos hR 2).ne']
  unfold secondPartial
  rw [he, pressureTail_fderiv_scale hF (R ^ 2 * R⁻¹) R⁻¹ x,
    hcancel, one_smul] <;> rfl

/-- The square-integral estimate is invariant under the rescaling of
the potential and its right hand side. -/
lemma pressureTail_rescale_estimate {f q : Plane → ℝ} {D R : ℝ} (hR : 0 < R)
    (h : (∫ y, q y ^ 2) ≤ D * (∫ y : Plane, f (R • y) ^ 2)) :
    (∫ x : Plane, q (R⁻¹ • x) ^ 2) ≤ D * (∫ x, f x ^ 2) := by
  calc
    (∫ x : Plane, q (R⁻¹ • x) ^ 2)
        = R ^ 2 * (∫ y, q y ^ 2) :=
      pressureTail_integral_inv_smul (fun y => q y ^ 2) hR
    _ ≤ R ^ 2 * (D * (∫ y : Plane, f (R • y) ^ 2)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = D * (∫ x, f x ^ 2) := by
      rw [pressureTail_integral_smul (fun y => f y ^ 2) hR,
        mul_left_comm (R ^ 2) D, ← mul_assoc (R ^ 2),
        mul_inv_cancel₀ (pow_pos hR 2).ne', one_mul]

/-! ### The potential on a disc of arbitrary radius -/

/-- Continuity on the closed ball and the decay estimate outside it give
a global bound. Together with integrability this gives square integrability. -/
lemma pressureTail_integrable_sq_of_decay {F : Plane → ℝ} (hc : Continuous F)
    (hi : Integrable F volume) {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hdec : ∀ x, 4 ≤ ‖x - (0 : Plane)‖ →
      |F x| ≤ D * ‖x - (0 : Plane)‖⁻¹ ^ 3 * L) :
    Integrable (fun x => F x ^ 2) volume := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Plane) 4).exists_bound_of_continuousOn
    hc.continuousOn
  have hbound : ∀ x, ‖F x‖ ≤ max K (D * L) := by
    intro x
    rcases le_or_gt ‖x - (0 : Plane)‖ 4 with hx | hx
    · have hx' : x ∈ Metric.closedBall (0 : Plane) 4 :=
        mem_closedBall_iff_norm.2 hx
      exact (hK x hx').trans (le_max_left _ _)
    · have hp : 0 < ‖x - (0 : Plane)‖ := by linarith
      have hinv : ‖x - (0 : Plane)‖⁻¹ ≤ 1 := by
        rw [← one_div, div_le_iff₀ hp, one_mul]
        linarith
      have hpow : ‖x - (0 : Plane)‖⁻¹ ^ 3 ≤ 1 :=
        pow_le_one₀ (inv_pos.2 hp).le hinv
      have hmul : D * ‖x - (0 : Plane)‖⁻¹ ^ 3 ≤ D :=
        mul_le_of_le_one_right hD hpow
      rw [Real.norm_eq_abs]
      exact (hdec x hx.le).trans
        ((mul_le_mul_of_nonneg_right hmul hL).trans (le_max_right _ _))
  simp only [pow_two]
  exact hi.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hbound)

/-- The potential estimate with support in the disc of radius `2R`.
We record integrability of both the second derivatives and their squares. -/
lemma pressureTail_potential :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 0 < R → ∀ f : Plane → ℝ, ContDiff ℝ ∞ f →
      (∀ x, 2 * R < ‖x‖ → f x = 0) → (∫ x, f x) = 0 →
      ∃ N : Plane → ℝ, ContDiff ℝ ∞ N ∧ Δ N = f ∧
        (∀ i j, Integrable (secondPartial i j N) volume) ∧
        (∀ i j, Integrable (fun x => secondPartial i j N x ^ 2) volume) ∧
        (∀ i j, (∫ x, secondPartial i j N x ^ 2) ≤ D * (∫ x, f x ^ 2)) := by
  obtain ⟨D, hD, hpot⟩ := exists_potential
  refine ⟨D, hD, ?_⟩
  intro R hR f hf hs hm
  let F : Plane → ℝ := fun y => f (R • y)
  have hF : ContDiff ℝ ∞ F :=
    hf.comp (contDiff_const_smul R)
  have hFs : ∀ y : Plane, 2 < ‖y - (0 : Plane)‖ → F y = 0 := by
    intro y hy
    rw [sub_zero] at hy
    change f (R • y) = 0
    apply hs
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm R]
    exact mul_lt_mul_of_pos_right hy hR
  have hFm : (∫ y, F y) = 0 := by
    change (∫ y : Plane, f (R • y)) = 0
    rw [pressureTail_integral_smul f hR, hm, mul_zero]
  obtain ⟨H, hH, hLap, hInt, hSq, hDec⟩ :=
    hpot (0 : Plane) F hF hFs hFm
  have hCont : ∀ i j, Continuous (secondPartial i j H) :=
    fun i j => pressureTail_continuous_secondPartial hH i j
  have hL : 0 ≤ (∫ y, |F y|) :=
    integral_nonneg fun y => abs_nonneg _
  have hIntSq : ∀ i j, Integrable (fun y => secondPartial i j H y ^ 2) volume := by
    intro i j
    exact pressureTail_integrable_sq_of_decay
      (hCont i j) (hInt i j) hD.le hL (hDec i j)
  let N : Plane → ℝ := fun x => R ^ 2 * H (R⁻¹ • x)
  have hN : ContDiff ℝ ∞ N :=
    contDiff_const.mul (hH.comp (contDiff_const_smul R⁻¹))
  have hpart : ∀ i j : Fin 2, secondPartial i j N =
      fun x => secondPartial i j H (R⁻¹ • x) :=
    fun i j => funext fun x => pressureTail_secondPartial_scale hH hR i j x
  have hNlap : Δ N = f := by
    funext x
    rw [laplacian_eq_sum_secondPartial (hN.of_le two_le_infty) x]
    calc
      (∑ i, secondPartial i i N x) =
          ∑ i, secondPartial i i H (R⁻¹ • x) :=
        Finset.sum_congr rfl fun i _ => congrFun (hpart i i) x
      _ = Δ H (R⁻¹ • x) :=
        (laplacian_eq_sum_secondPartial (hH.of_le two_le_infty) _).symm
      _ = F (R⁻¹ • x) := hLap _
      _ = f x := by
        change f (R • (R⁻¹ • x)) = f x
        rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  refine ⟨N, hN, hNlap, ?_, ?_, ?_⟩
  · intro i j
    rw [hpart i j]
    exact pressureTail_integrable_smul (hCont i j) (hInt i j) (inv_pos.2 hR)
  · intro i j
    rw [hpart i j]
    exact pressureTail_integrable_smul ((hCont i j).pow 2)
      (hIntSq i j) (inv_pos.2 hR)
  · intro i j
    rw [hpart i j]
    exact pressureTail_rescale_estimate (f := f) (q := secondPartial i j H)
      (D := D) hR (hSq i j)

/-! ### Estimates for square integrals -/

/-- A scalar function dominated by a constant times the norm of an `L²`
field has the corresponding square-integral bound. -/
lemma pressureTail_square_le {f : Plane → ℝ} {w : Plane → Plane} {A B : ℝ}
    (hf : Continuous f) (hB : 0 ≤ B)
    (hw : eLpNorm w 2 volume ≤ ENNReal.ofReal B)
    (h : ∀ x, |f x| ≤ A * ‖w x‖) :
    Integrable (fun x => f x ^ 2) volume ∧
      (∫ x, f x ^ 2) ≤ (A * B) ^ 2 := by
  obtain ⟨iw, hw2⟩ := integral_norm_sq_le hB hw
  have hsq : ∀ x, f x ^ 2 ≤ A ^ 2 * ‖w x‖ ^ 2 := by
    intro x
    have h1 := pow_le_pow_left₀ (abs_nonneg (f x)) (h x) 2
    rw [sq_abs, mul_pow] at h1
    exact h1
  have hi : Integrable (fun x => A ^ 2 * ‖w x‖ ^ 2) volume :=
    iw.const_mul (A ^ 2)
  have iF : Integrable (fun x => f x ^ 2) volume := by
    refine hi.mono' (hf.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg (f x))]
    exact hsq x
  refine ⟨iF, (integral_mono iF hi hsq).trans ?_⟩
  rw [integral_const_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left hw2 (sq_nonneg A)

/-- Cauchy--Schwarz for two continuous real functions, with bounds on the
integrals of their squares. The proof also covers vanishing bounds. -/
lemma pressureTail_cauchy {a b : Plane → ℝ} {A B : ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (ia : Integrable (fun x => a x ^ 2) volume)
    (ib : Integrable (fun x => b x ^ 2) volume)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha2 : (∫ x, a x ^ 2) ≤ A ^ 2)
    (hb2 : (∫ x, b x ^ 2) ≤ B ^ 2) :
    |∫ x, a x * b x| ≤ A * B := by
  have iab : Integrable (fun x => a x * b x) volume := by
    refine (ia.add ib).mono' (ha.mul hb).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    change ‖a x * b x‖ ≤ a x ^ 2 + b x ^ 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;>
      nlinarith only [sq_nonneg (a x + b x), sq_nonneg (a x - b x)]
  let I : ℝ := ∫ x, a x * b x
  have hquad : ∀ u v : ℝ,
      2 * u * v * I ≤ u ^ 2 * A ^ 2 + v ^ 2 * B ^ 2 := by
    intro u v
    have iu : Integrable (fun x => u ^ 2 * a x ^ 2) volume :=
      ia.const_mul (u ^ 2)
    have iv : Integrable (fun x => v ^ 2 * b x ^ 2) volume :=
      ib.const_mul (v ^ 2)
    calc
      2 * u * v * I = (∫ x, 2 * u * v * (a x * b x)) :=
        (integral_const_mul _ _).symm
      _ ≤ (∫ x, (u ^ 2 * a x ^ 2 + v ^ 2 * b x ^ 2)) := by
        refine integral_mono (iab.const_mul (2 * u * v)) (iu.add iv) ?_
        intro x
        change 2 * u * v * (a x * b x) ≤
          u ^ 2 * a x ^ 2 + v ^ 2 * b x ^ 2
        nlinarith only [sq_nonneg (u * a x - v * b x)]
      _ = u ^ 2 * (∫ x, a x ^ 2) + v ^ 2 * (∫ x, b x ^ 2) := by
        rw [integral_add iu iv, integral_const_mul, integral_const_mul]
      _ ≤ u ^ 2 * A ^ 2 + v ^ 2 * B ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left ha2 (sq_nonneg u))
          (mul_le_mul_of_nonneg_left hb2 (sq_nonneg v))
  change |I| ≤ A * B
  refine (sq_le_sq₀ (abs_nonneg I) (mul_nonneg hA hB)).1 ?_
  rw [sq_abs]
  rcases hA.eq_or_lt with h0 | hp
  · have h := hquad (B ^ 2 + 1) I
    rw [← h0] at h ⊢
    nlinarith only [h, sq_nonneg (B * I)]
  · refine le_of_mul_le_mul_left ?_ (pow_pos hp 2)
    nlinarith only [hquad I (A ^ 2)]

/-- Estimate one component of the double Riesz transform pairing. -/
lemma pressureTail_component {v : Plane → Plane} {M B T : ℝ}
    (hv : Continuous v) (hvM : ∀ x, ‖v x‖ ≤ M) (hB : 0 ≤ B)
    (hv2 : eLpNorm v 2 volume ≤ ENNReal.ofReal B)
    (i j : Fin 2) {q : Plane → ℝ} (hq : Continuous q)
    (iq : Integrable (fun x => q x ^ 2) volume)
    (hT : 0 ≤ T) (hq2 : (∫ x, q x ^ 2) ≤ T ^ 2) :
    |∫ x, v x i * v x j * q x| ≤ M * B * T := by
  have hM : 0 ≤ M := (norm_nonneg (v 0)).trans (hvM 0)
  have hcoord : ∀ k : Fin 2, Continuous (fun x => v x k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).continuous.comp hv
  have ha : Continuous (fun x => v x i * v x j) :=
    (hcoord i).mul (hcoord j)
  have hpt : ∀ x, |v x i * v x j| ≤ M * ‖v x‖ := by
    intro x
    rw [abs_mul]
    exact mul_le_mul ((norm_apply_le (v x) i).trans (hvM x))
      (norm_apply_le (v x) j) (abs_nonneg _) hM
  obtain ⟨ia, ha2⟩ := pressureTail_square_le (A := M) ha hB hv2 hpt
  exact pressureTail_cauchy ha hq ia iq (mul_nonneg hM hB) hT ha2 hq2

/-- There are four terms in the pressure pairing in the plane. -/
lemma pressureTail_sum_le (a : Fin 2 → Fin 2 → ℝ) {K : ℝ}
    (ha : ∀ i j, |a i j| ≤ K) :
    |∑ i, ∑ j, a i j| ≤ 4 * K := by
  have hrow : ∀ i : Fin 2, ‖∑ j, a i j‖ ≤ ∑ _j : Fin 2, K := by
    intro i
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Real.norm_eq_abs]
    exact ha i j
  rw [← Real.norm_eq_abs]
  calc
    ‖∑ i, ∑ j, a i j‖ ≤ ∑ i, ‖∑ j, a i j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, K :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = 4 * K := by
      simp only [Fin.sum_univ_two]
      ring

/-! ### Duality with the canonical pressure -/

/-- A bound for the canonical pressure paired with the Laplacian of a
potential whose second derivatives have a common `L²` bound. -/
lemma pressureTail_pairing {v : Plane → Plane} {p f N : Plane → ℝ}
    {M B T : ℝ} (hv : Continuous v) (hp : IsCanonicalPressure v p)
    (hvM : ∀ x, ‖v x‖ ≤ M) (hB : 0 ≤ B)
    (hv2 : eLpNorm v 2 volume ≤ ENNReal.ofReal B)
    (hN : ContDiff ℝ ∞ N) (hLap : Δ N = f)
    (hs : HasCompactSupport f) (hm : (∫ x, f x) = 0)
    (hi : ∀ i j, Integrable (secondPartial i j N) volume)
    (hi2 : ∀ i j, Integrable (fun x => secondPartial i j N x ^ 2) volume)
    (hT : 0 ≤ T)
    (hbound : ∀ i j, (∫ x, secondPartial i j N x ^ 2) ≤ T ^ 2) :
    |∫ x, p x * f x| ≤ 4 * (M * B * T) := by
  have hsN : HasCompactSupport (Δ N) := by
    rw [hLap]
    exact hs
  have hmN : (∫ x, Δ N x) = 0 := by
    rw [hLap]
    exact hm
  have he := hp.2 N hN hsN hmN hi
  rw [hLap] at he
  have hterm : ∀ i j : Fin 2,
      |∫ x, v x i * v x j * secondPartial i j N x| ≤ M * B * T := by
    intro i j
    exact pressureTail_component hv hvM hB hv2 i j
      (pressureTail_continuous_secondPartial hN i j)
      (hi2 i j) hT (hbound i j)
  rw [he, abs_neg]
  exact pressureTail_sum_le
    (fun i j => ∫ x, v x i * v x j * secondPartial i j N x) hterm

/-- The pressure term of the energy balance on the disc of radius `R` is at most of order `1/R`. It
is estimated by duality from the definition of the canonical pressure. -/
theorem exists_pressure_tail (g : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v w : Plane → Plane) (p : Plane → ℝ) (M B₁ B₂ : ℝ), Continuous v →
      IsCanonicalPressure v p → (∀ x, ‖v x‖ ≤ M) → 0 ≤ B₁ → 0 ≤ B₂ →
      eLpNorm v 2 volume ≤ ENNReal.ofReal B₁ → ContDiff ℝ ∞ w → (∀ x, divergence w x = 0) →
      eLpNorm w 2 volume ≤ ENNReal.ofReal B₂ → ∀ R : ℝ, 0 < R →
        |∫ x, p x * fderiv ℝ (discCutoff g R) x (w x)| ≤ C * M * B₁ * B₂ / R := by
  obtain ⟨K, hK, hder⟩ := pressureTail_cutoff_bound g
  obtain ⟨D, hD, hpot⟩ := pressureTail_potential
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  refine ⟨4 * Real.sqrt D * K, by positivity, ?_⟩
  intro v w p M B₁ B₂ hv hp hvM hB₁ hB₂ hv2 hw hd hw2 R hR
  let f : Plane → ℝ := fun x => fderiv ℝ (discCutoff g R) x (w x)
  have hf : ContDiff ℝ ∞ f :=
    (pressureTail_test g hR hw hd).1
  have hfs : ∀ x, 2 * R < ‖x‖ → f x = 0 :=
    (pressureTail_test g hR hw hd).2.1
  have hfm : (∫ x, f x) = 0 :=
    (pressureTail_test g hR hw hd).2.2
  have hfc : HasCompactSupport f :=
    hasCompactSupport_of_norm hfs
  -- The cutoff derivative costs one power of the radius.
  have hpt : ∀ x, |f x| ≤ K / R * ‖w x‖ := by
    intro x
    change |fderiv ℝ (discCutoff g R) x (w x)| ≤ K / R * ‖w x‖
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (discCutoff g R) x).le_opNorm (w x)).trans
      (mul_le_mul_of_nonneg_right (hder R hR x) (norm_nonneg _))
  have hf2 : (∫ x, f x ^ 2) ≤ (K / R * B₂) ^ 2 :=
    (pressureTail_square_le (A := K / R) hf.continuous hB₂ hw2 hpt).2
  -- Construct the potential and bound the square integrals of its Hessian.
  obtain ⟨N, hN, hLap, hi, hi2, hq⟩ := hpot R hR f hf hfs hfm
  let T : ℝ := Real.sqrt D * (K / R * B₂)
  have hT : 0 ≤ T :=
    mul_nonneg hsqrt.le (mul_nonneg (div_nonneg hK.le hR.le) hB₂)
  have hbound : ∀ i j, (∫ x, secondPartial i j N x ^ 2) ≤ T ^ 2 := by
    intro i j
    change (∫ x, secondPartial i j N x ^ 2) ≤
      (Real.sqrt D * (K / R * B₂)) ^ 2
    rw [mul_pow, Real.sq_sqrt hD.le]
    exact (hq i j).trans (mul_le_mul_of_nonneg_left hf2 hD.le)
  -- Apply the defining duality identity for the canonical pressure.
  change |∫ x, p x * f x| ≤ 4 * Real.sqrt D * K * M * B₁ * B₂ / R
  calc
    |∫ x, p x * f x| ≤ 4 * (M * B₁ * T) :=
      pressureTail_pairing hv hp hvM hB₁ hv2 hN hLap hfc hfm hi hi2 hT hbound
    _ = 4 * Real.sqrt D * K * M * B₁ * B₂ / R := by
      simp only [T, div_eq_mul_inv]
      ring

end NestedVortices
