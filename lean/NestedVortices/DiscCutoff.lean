-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Calculus
public import NestedVortices.Series

/-!
# The cutoff on a disc of radius `R`, and the Cauchy--Schwarz inequality

The energy balances of Section 5 are localized with the cutoff `g(|x|/R)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- The cutoff `g(|x|/R)`. -/
def discCutoff (g : Cutoff) (R : ℝ) (x : Plane) : ℝ := g.toFun (‖x‖ / R)

lemma discCutoff_eq_sqProfile (g : Cutoff) {R : ℝ} (hR : 0 < R) (x : Plane) :
    discCutoff g R x = sqProfile g (‖x‖ ^ 2 / R ^ 2) :=
  (sqProfile_norm_sq g x hR).symm

lemma contDiff_discCutoff (g : Cutoff) {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (discCutoff g R) := by
  rw [show discCutoff g R = fun x => sqProfile g (‖x‖ ^ 2 / R ^ 2) from
    funext fun x => discCutoff_eq_sqProfile g hR x]
  exact (contDiff_sqProfile g).comp ((contDiff_norm_sq ℝ).div_const _)

lemma discCutoff_nonneg (g : Cutoff) (R : ℝ) (x : Plane) : 0 ≤ discCutoff g R x := g.nonneg _

lemma discCutoff_le_one (g : Cutoff) (R : ℝ) (x : Plane) : discCutoff g R x ≤ 1 := g.le_one _

lemma discCutoff_eq_one (g : Cutoff) {R : ℝ} (hR : 0 < R) {x : Plane} (h : ‖x‖ ≤ R) :
    discCutoff g R x = 1 :=
  g.eq_one _ (((div_le_one hR).2 h).trans (by norm_num))

lemma discCutoff_eq_zero (g : Cutoff) {R : ℝ} (hR : 0 < R) {x : Plane} (h : 2 * R ≤ ‖x‖) :
    discCutoff g R x = 0 :=
  g.eq_zero _ ((le_div_iff₀ hR).2 h)

lemma hasCompactSupport_discCutoff (g : Cutoff) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (discCutoff g R) :=
  hasCompactSupport_of_norm (r := 2 * R) fun _ hx => discCutoff_eq_zero g hR hx.le

lemma discCutoff_eq_unit (g : Cutoff) {R : ℝ} (hR : 0 < R) :
    discCutoff g R = fun x => discCutoff g 1 (R⁻¹ • x) := by
  funext x
  unfold discCutoff
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), div_one, div_eq_inv_mul]

/-- The gradient of the cutoff is of order `1/R`. -/
lemma exists_norm_fderiv_discCutoff_le (g : Cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x, ‖fderiv ℝ (discCutoff g R) x‖ ≤ C / R := by
  obtain ⟨C, hC⟩ := ((hasCompactSupport_discCutoff g one_pos).fderiv
    (𝕜 := ℝ)).exists_bound_of_continuous
      ((contDiff_discCutoff g one_pos).continuous_fderiv (by simp))
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun R hR x => ?_⟩
  have h : fderiv ℝ (discCutoff g R) x = R⁻¹ • fderiv ℝ (discCutoff g 1) (R⁻¹ • x) := by
    rw [discCutoff_eq_unit g hR]
    exact fderiv_comp_smul (f := discCutoff g 1) (x := x) R⁻¹
  rw [h, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.2 hR.le)

/-- The Cauchy--Schwarz inequality with bounds of the two norms. -/
lemma abs_integral_mul_le_of_eLpNorm {f h : Plane → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : eLpNorm f 2 volume ≤ ENNReal.ofReal a) (hh : eLpNorm h 2 volume ≤ ENNReal.ofReal b) :
    |∫ x, f x * h x| ≤ a * b := by
  have hfm : MemLp f 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hf.trans_lt ENNReal.ofReal_lt_top)
  have hhm : MemLp h 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hh.trans_lt ENNReal.ofReal_lt_top)
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure Plane)) (f := f) (g := h)
    (p := 2) (q := 2) (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    (by rw [h2]; exact hfm) (by rw [h2]; exact hhm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have h3 : Real.sqrt (∫ x, ‖f x‖ ^ 2) ≤ a :=
    (Real.sqrt_le_left ha).2 (integral_norm_sq_le ha hf).2
  have h4 : Real.sqrt (∫ x, ‖h x‖ ^ 2) ≤ b :=
    (Real.sqrt_le_left hb).2 (integral_norm_sq_le hb hh).2
  calc |∫ x, f x * h x| ≤ ∫ x, ‖f x * h x‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ * ‖h x‖ := by simp only [norm_mul]
    _ ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (∫ x, ‖h x‖ ^ 2) := hcs
    _ ≤ a * b := mul_le_mul h3 h4 (Real.sqrt_nonneg _) ha

lemma continuous_fderiv_discCutoff_apply (g : Cutoff) {R : ℝ} (hR : 0 < R) {w : Plane → Plane}
    (hw : Continuous w) : Continuous fun x => fderiv ℝ (discCutoff g R) x (w x) :=
  ((contDiff_discCutoff g hR).continuous_fderiv (by simp)).clm_apply hw

lemma integrable_mul_fderiv_discCutoff (g : Cutoff) {R : ℝ} (hR : 0 < R) {p : Plane → ℝ}
    {w : Plane → Plane} (hp : Continuous p) (hw : Continuous w) :
    Integrable (fun x => p x * fderiv ℝ (discCutoff g R) x (w x)) volume := by
  refine (hp.mul (continuous_fderiv_discCutoff_apply g hR hw)).integrable_of_hasCompactSupport ?_
  refine ((hasCompactSupport_discCutoff g hR).fderiv (𝕜 := ℝ)).mono fun x hx => ?_
  rw [Function.mem_support] at hx ⊢
  intro h0
  refine hx ?_
  change p x * fderiv ℝ (discCutoff g R) x (w x) = 0
  rw [h0]
  exact mul_zero _

/-- For a pressure with finite `L²` norm the pressure term of the energy balance on the disc of
radius `R` is of order `1/R`. -/
lemma exists_abs_integral_mul_fderiv_discCutoff_le (g : Cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Plane → ℝ) (w : Plane → Plane) (B₁ B₂ : ℝ), 0 ≤ B₁ → 0 ≤ B₂ →
      Continuous w → eLpNorm p 2 volume ≤ ENNReal.ofReal B₁ →
      eLpNorm w 2 volume ≤ ENNReal.ofReal B₂ → ∀ R : ℝ, 0 < R →
        |∫ x, p x * fderiv ℝ (discCutoff g R) x (w x)| ≤ C * B₁ * B₂ / R := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_discCutoff_le g
  refine ⟨C, hC0, fun p w B₁ B₂ hB₁ hB₂ hw hp2 hw2 R hR => ?_⟩
  obtain ⟨hi, hle⟩ := integral_norm_sq_le hB₂ hw2
  have hc := continuous_fderiv_discCutoff_apply g hR hw
  have hpt : ∀ x, ‖fderiv ℝ (discCutoff g R) x (w x)‖ ^ 2 ≤ (C / R) ^ 2 * ‖w x‖ ^ 2 := by
    intro x
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((fderiv ℝ (discCutoff g R) x).le_opNorm (w x)).trans
        (mul_le_mul_of_nonneg_right (hC R hR x) (norm_nonneg _))) 2
  have hi2 : Integrable (fun x => ‖fderiv ℝ (discCutoff g R) x (w x)‖ ^ 2) volume := by
    refine (hi.const_mul ((C / R) ^ 2)).mono' (hc.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x
  have h2 : eLpNorm (fun x => fderiv ℝ (discCutoff g R) x (w x)) 2 volume
      ≤ ENNReal.ofReal (C / R * B₂) := by
    refine eLpNorm_two_le hc.aestronglyMeasurable (by positivity) hi2 ?_
    calc ∫ x, ‖fderiv ℝ (discCutoff g R) x (w x)‖ ^ 2
        ≤ ∫ x, (C / R) ^ 2 * ‖w x‖ ^ 2 := integral_mono hi2 (hi.const_mul _) hpt
      _ = (C / R) ^ 2 * ∫ x, ‖w x‖ ^ 2 := integral_const_mul _ _
      _ ≤ (C / R) ^ 2 * B₂ ^ 2 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (C / R * B₂) ^ 2 := by ring
  refine (abs_integral_mul_le_of_eLpNorm hB₁ (by positivity) hp2 h2).trans (le_of_eq ?_)
  ring

end NestedVortices
