-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Calculus

/-!
# The Oseen kernel and the heat kernel of the plane

By scaling, all estimates reduce to the heat kernel at the time one, whose derivatives decay faster
than every power. The time integral in the Oseen kernel is then estimated with an exact
antiderivative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Scaling of the heat kernel -/

theorem heatKernel_scale {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x : Plane) :
    heatKernel (c ^ 2 * t) (c • x) = (c ^ 2)⁻¹ * heatKernel t x := by
  have h1 : -‖c • x‖ ^ 2 / (4 * (c ^ 2 * t)) = -‖x‖ ^ 2 / (4 * t) := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    field_simp
  unfold heatKernel
  rw [h1, show 4 * Real.pi * (c ^ 2 * t) = c ^ 2 * (4 * Real.pi * t) by ring, mul_inv, mul_assoc]

theorem heatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : Plane) : 0 ≤ heatKernel t x := by
  have := Real.pi_pos
  unfold heatKernel
  positivity

lemma oseen_heatKernel_eq {s : ℝ} (hs : 0 < s) :
    heatKernel s = fun x : Plane => s⁻¹ • heatKernel 1 ((Real.sqrt s)⁻¹ • x) := by
  funext x
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h := heatKernel_scale hr one_pos ((Real.sqrt s)⁻¹ • x)
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, Real.sq_sqrt hs.le, mul_one] at h
  rw [h, smul_eq_mul]

lemma oseen_contDiff (s : ℝ) : ContDiff ℝ ∞ (heatKernel s) := by
  unfold heatKernel
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const _))

/-- All derivatives of the heat kernel at the time `s` in terms of those at the time one. -/
lemma oseen_iteratedFDeriv_eq (n : ℕ) {s : ℝ} (hs : 0 < s) (x : Plane) :
    iteratedFDeriv ℝ n (heatKernel s) x =
      s⁻¹ • (Real.sqrt s)⁻¹ ^ n • iteratedFDeriv ℝ n (heatKernel 1) ((Real.sqrt s)⁻¹ • x) := by
  have hu : ContDiff ℝ n (heatKernel 1) := (oseen_contDiff 1).of_le (by exact_mod_cast le_top)
  have hv : ContDiff ℝ n fun y : Plane => heatKernel 1 ((Real.sqrt s)⁻¹ • y) :=
    hu.comp (contDiff_const_smul _)
  rw [oseen_heatKernel_eq hs, iteratedFDeriv_const_smul_apply' hv.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hu]

/-! ### Decay of the derivatives at the time one -/

/-- The exponent `-|x|²/4` of the heat kernel at the time one. -/
def oseenPhase (x : Plane) : ℝ := -‖x‖ ^ 2 / 4

/-- The derivative of the exponent, as a linear function of the point. -/
def oseenPhaseDeriv : Plane →L[ℝ] Plane →L[ℝ] ℝ := (-(1 / 2) : ℝ) • innerSL ℝ

lemma oseenPhaseDeriv_apply (x y : Plane) : oseenPhaseDeriv x y = -(1 / 2) * ⟪x, y⟫_ℝ := rfl

lemma oseen_fderiv_phase : fderiv ℝ oseenPhase = fun x => oseenPhaseDeriv x := by
  funext x
  have h : HasFDerivAt (fun y : Plane => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt oseenPhase ((-(1 / 4) : ℝ) • (2 • innerSL ℝ x)) x := by
    have h3 := h.const_smul (-(1 / 4) : ℝ)
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    change -‖y‖ ^ 2 / 4 = -(1 / 4) * ‖y‖ ^ 2
    ring
  rw [h2.fderiv]
  ext y
  change -(1 / 4) * (2 • ⟪x, y⟫_ℝ) = -(1 / 2) * ⟪x, y⟫_ℝ
  rw [nsmul_eq_mul]
  push_cast
  ring

lemma oseen_norm_phaseDeriv_apply_le (x : Plane) : ‖oseenPhaseDeriv x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  rw [oseenPhaseDeriv_apply, norm_mul]
  have h1 : ‖(-(1 / 2) : ℝ)‖ ≤ 1 := by rw [norm_neg]; norm_num
  calc ‖(-(1 / 2) : ℝ)‖ * ‖⟪x, y⟫_ℝ‖ ≤ 1 * (‖x‖ * ‖y‖) :=
        mul_le_mul h1 (norm_inner_le_norm x y) (norm_nonneg _) zero_le_one
    _ = ‖x‖ * ‖y‖ := one_mul _

lemma oseen_norm_phaseDeriv_le : ‖oseenPhaseDeriv‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact oseen_norm_phaseDeriv_apply_le x

lemma oseen_contDiff_phase : ContDiff ℝ ∞ oseenPhase :=
  (contDiff_norm_sq ℝ).neg.div_const _

/-- The derivatives of order one, two and three of the exponent. -/
lemma oseen_norm_iteratedFDeriv_phase_le (x : Plane) (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    ‖iteratedFDeriv ℝ n oseenPhase x‖ ≤ (1 + ‖x‖) ^ n := by
  have hx : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have hfd : fderiv ℝ (fun y => oseenPhaseDeriv y) = fun _ => oseenPhaseDeriv :=
    funext fun y => oseenPhaseDeriv.fderiv
  obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, oseen_fderiv_phase, pow_one]
    exact (oseen_norm_phaseDeriv_apply_le x).trans (le_add_of_nonneg_left zero_le_one)
  · rw [← norm_iteratedFDeriv_fderiv, oseen_fderiv_phase, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_zero, hfd]
    exact oseen_norm_phaseDeriv_le.trans (one_le_pow₀ hx)
  · rw [← norm_iteratedFDeriv_fderiv, oseen_fderiv_phase, ← norm_iteratedFDeriv_fderiv, hfd,
      iteratedFDeriv_const_of_ne one_ne_zero]
    simp only [Pi.zero_apply, norm_zero]
    positivity

lemma oseen_norm_iteratedFDeriv_exp (n : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ n Real.exp y‖ = Real.exp y := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_of_nonneg (Real.exp_pos y).le]

/-- A Gaussian absorbs eight powers. -/
lemma oseen_pow_mul_exp_le {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ 8 * Real.exp (-r ^ 2 / 4) ≤ 98304 * Real.exp (1 / 4) := by
  have h1 : ((1 + r ^ 2) / 4) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp ((1 + r ^ 2) / 4) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 4
  have hf : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf, div_le_iff₀ (by norm_num)] at h1
  have h2 : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith only [sq_nonneg (1 - r)]
  have h3 : ((1 + r) ^ 2) ^ 4 ≤ (2 * (1 + r ^ 2)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
  have h4 : (1 + r) ^ 8 ≤ 98304 * Real.exp ((1 + r ^ 2) / 4) := by
    calc (1 + r) ^ 8 = ((1 + r) ^ 2) ^ 4 := by ring
      _ ≤ (2 * (1 + r ^ 2)) ^ 4 := h3
      _ = 4096 * ((1 + r ^ 2) / 4) ^ 4 := by ring
      _ ≤ 4096 * (Real.exp ((1 + r ^ 2) / 4) * 24) := by linarith only [h1]
      _ = 98304 * Real.exp ((1 + r ^ 2) / 4) := by ring
  calc (1 + r) ^ 8 * Real.exp (-r ^ 2 / 4)
      ≤ 98304 * Real.exp ((1 + r ^ 2) / 4) * Real.exp (-r ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 98304 * Real.exp (1 / 4) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

lemma oseen_unit_eq : heatKernel 1 = fun x : Plane =>
    (4 * Real.pi)⁻¹ • (Real.exp ∘ oseenPhase) x := by
  funext x
  simp only [heatKernel, oseenPhase, Function.comp_apply, mul_one, smul_eq_mul]

/-- The derivatives up to order three of the heat kernel at the time one decay like the fourth
power. -/
lemma oseen_exists_unit_decay : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≤ 3 → ∀ x : Plane,
    ‖iteratedFDeriv ℝ n (heatKernel 1) x‖ ≤ C * ((1 + ‖x‖) ^ 4)⁻¹ := by
  refine ⟨6 * (98304 * Real.exp (1 / 4)), by positivity, fun n hn x => ?_⟩
  have hx : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have hx0 : 0 < 1 + ‖x‖ := one_pos.trans_le hx
  have hcomp : ContDiff ℝ ∞ (Real.exp ∘ oseenPhase) := Real.contDiff_exp.comp oseen_contDiff_phase
  have h1 : ‖iteratedFDeriv ℝ n (Real.exp ∘ oseenPhase) x‖
      ≤ (Nat.factorial n : ℝ) * Real.exp (oseenPhase x) * (1 + ‖x‖) ^ n :=
    norm_iteratedFDeriv_comp_le (N := ∞) Real.contDiff_exp oseen_contDiff_phase
      (by exact_mod_cast le_top) x
      (fun i _ => (oseen_norm_iteratedFDeriv_exp i _).le)
      (fun i hi1 hi2 => oseen_norm_iteratedFDeriv_phase_le x i hi1 (hi2.trans hn))
  have hfac : (Nat.factorial n : ℝ) ≤ 6 := by
    have : Nat.factorial n ≤ Nat.factorial 3 := Nat.factorial_le hn
    calc (Nat.factorial n : ℝ) ≤ (Nat.factorial 3 : ℝ) := by exact_mod_cast this
      _ = 6 := by norm_num [Nat.factorial]
  have hpi : (4 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three])
  have hpi0 : 0 ≤ (4 * Real.pi)⁻¹ := by have := Real.pi_pos; positivity
  have h2 : (1 + ‖x‖) ^ n * (1 + ‖x‖) ^ 4 ≤ (1 + ‖x‖) ^ 8 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hx (by omega)
  rw [oseen_unit_eq, iteratedFDeriv_const_smul_apply'
    ((hcomp.of_le (by exact_mod_cast le_top) : ContDiff ℝ n _).contDiffAt), norm_smul,
    Real.norm_of_nonneg hpi0, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (4 * Real.pi)⁻¹ * ‖iteratedFDeriv ℝ n (fun x => (Real.exp ∘ oseenPhase) x) x‖
        * (1 + ‖x‖) ^ 4
      ≤ 1 * ((Nat.factorial n : ℝ) * Real.exp (oseenPhase x) * (1 + ‖x‖) ^ n)
        * (1 + ‖x‖) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpi h1 (norm_nonneg _) zero_le_one) (by positivity)
    _ = (Nat.factorial n : ℝ) * (Real.exp (oseenPhase x) * ((1 + ‖x‖) ^ n * (1 + ‖x‖) ^ 4)) := by
        ring
    _ ≤ 6 * (Real.exp (oseenPhase x) * (1 + ‖x‖) ^ 8) :=
        mul_le_mul hfac (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
          (by positivity) (by norm_num)
    _ ≤ 6 * (98304 * Real.exp (1 / 4)) := by
        have h := oseen_pow_mul_exp_le (norm_nonneg x)
        rw [mul_comm] at h
        exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- The derivatives up to order three of the heat kernel at the time `s`. -/
lemma oseen_norm_iteratedFDeriv_le {C : ℝ} (hC : ∀ n : ℕ, n ≤ 3 → ∀ x : Plane,
    ‖iteratedFDeriv ℝ n (heatKernel 1) x‖ ≤ C * ((1 + ‖x‖) ^ 4)⁻¹) {n : ℕ} (hn : n ≤ 3)
    {s : ℝ} (hs : 0 < s) (x : Plane) :
    ‖iteratedFDeriv ℝ n (heatKernel s) x‖
      ≤ C * (Real.sqrt s ^ 2 * (Real.sqrt s)⁻¹ ^ n * ((Real.sqrt s + ‖x‖) ^ 4)⁻¹) := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hden : 0 < Real.sqrt s + ‖x‖ := add_pos_of_pos_of_nonneg hr (norm_nonneg x)
  have h1 : 1 + ‖(Real.sqrt s)⁻¹ • x‖ = (Real.sqrt s)⁻¹ * (Real.sqrt s + ‖x‖) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le, mul_add, inv_mul_cancel₀ hr.ne']
  have h2 := hC n hn ((Real.sqrt s)⁻¹ • x)
  rw [h1] at h2
  have hs2 : s⁻¹ = (Real.sqrt s ^ 2)⁻¹ := by rw [Real.sq_sqrt hs.le]
  rw [oseen_iteratedFDeriv_eq n hs x, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_pos.2 hs).le, Real.norm_of_nonneg (by positivity), hs2]
  calc (Real.sqrt s ^ 2)⁻¹ * ((Real.sqrt s)⁻¹ ^ n *
        ‖iteratedFDeriv ℝ n (heatKernel 1) ((Real.sqrt s)⁻¹ • x)‖)
      ≤ (Real.sqrt s ^ 2)⁻¹ * ((Real.sqrt s)⁻¹ ^ n *
        (C * (((Real.sqrt s)⁻¹ * (Real.sqrt s + ‖x‖)) ^ 4)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    _ = C * (Real.sqrt s ^ 2 * (Real.sqrt s)⁻¹ ^ n * ((Real.sqrt s + ‖x‖) ^ 4)⁻¹) := by
        rw [mul_pow, mul_inv, inv_pow (Real.sqrt s) 4, inv_inv]
        have : (Real.sqrt s ^ 2)⁻¹ * Real.sqrt s ^ 4 = Real.sqrt s ^ 2 := by
          field_simp
        calc _ = C * (((Real.sqrt s ^ 2)⁻¹ * Real.sqrt s ^ 4) * (Real.sqrt s)⁻¹ ^ n
              * ((Real.sqrt s + ‖x‖) ^ 4)⁻¹) := by ring
          _ = _ := by rw [this]

/-! ### The time integral -/

/-- The third derivative in the Oseen kernel. -/
def oseenThird (j k l : Fin 2) (s : ℝ) (x : Plane) : ℝ :=
  iteratedFDeriv ℝ 3 (heatKernel s) x ![basisVec l, basisVec j, basisVec k]

lemma oseenKernel_eq (j k l : Fin 2) (t : ℝ) (x : Plane) :
    oseenKernel j k l t x =
      (if j = k then fderiv ℝ (heatKernel t) x (basisVec l) else 0)
        + ∫ s in Ioi t, oseenThird j k l s x := rfl

lemma oseen_abs_apply_le (j k l : Fin 2) (M : Plane [×3]→L[ℝ] ℝ) :
    |M ![basisVec l, basisVec j, basisVec k]| ≤ ‖M‖ := by
  have h := M.le_opNorm ![basisVec l, basisVec j, basisVec k]
  rw [Fin.prod_univ_three] at h
  simpa [Real.norm_eq_abs] using h

lemma oseen_hasDerivAt {r : ℝ} (hr : 0 ≤ r) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun σ : ℝ => -(2 / 3) * ((Real.sqrt σ + r) ^ 3)⁻¹)
      ((Real.sqrt s)⁻¹ * ((Real.sqrt s + r) ^ 4)⁻¹) s := by
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hd : 0 < Real.sqrt s + r := add_pos_of_pos_of_nonneg hq hr
  have h1 : HasDerivAt (fun σ : ℝ => Real.sqrt σ + r) (1 / (2 * Real.sqrt s)) s :=
    (Real.hasDerivAt_sqrt hs.ne').add_const r
  have h2 := ((h1.fun_pow 3).fun_inv (pow_pos hd 3).ne').const_mul (-(2 / 3))
  refine h2.congr_deriv ?_
  push_cast
  field_simp

lemma oseen_tendsto {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun σ : ℝ => -(2 / 3) * ((Real.sqrt σ + r) ^ 3)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun σ : ℝ => Real.sqrt σ + r) atTop atTop :=
    tendsto_atTop_add_const_right _ r Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun σ : ℝ => ((Real.sqrt σ + r) ^ 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop three_ne_zero).comp h1)
  simpa only [mul_zero] using h2.const_mul (-(2 / 3) : ℝ)

lemma oseen_integral_bound {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹ * ((Real.sqrt s + r) ^ 4)⁻¹) (Ioi t) volume ∧
      ∫ s in Ioi t, (Real.sqrt s)⁻¹ * ((Real.sqrt s + r) ^ 4)⁻¹
        = 2 / 3 * ((Real.sqrt t + r) ^ 3)⁻¹ := by
  have hd : ∀ s ∈ Ici t, HasDerivAt (fun σ : ℝ => -(2 / 3) * ((Real.sqrt σ + r) ^ 3)⁻¹)
      ((Real.sqrt s)⁻¹ * ((Real.sqrt s + r) ^ 4)⁻¹) s :=
    fun s hs => oseen_hasDerivAt hr (ht.trans_le hs)
  have h0 : ∀ s ∈ Ioi t, 0 ≤ (Real.sqrt s)⁻¹ * ((Real.sqrt s + r) ^ 4)⁻¹ :=
    fun s _ => mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg s))
      (inv_nonneg.2 (pow_nonneg (add_nonneg (Real.sqrt_nonneg s) hr) 4))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd h0 (oseen_tendsto hr), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd h0 (oseen_tendsto hr)]
  ring

/-- The kernel of `e^{tΔ}P div` is bounded by `C(|x| + √t)^{-3}`. -/
theorem exists_abs_oseenKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (j k l : Fin 2) (t : ℝ), 0 < t → ∀ x : Plane,
      |oseenKernel j k l t x| ≤ C * (‖x‖ + Real.sqrt t) ^ (-3 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := oseen_exists_unit_decay
  refine ⟨2 * C, by positivity, fun j k l t ht x => ?_⟩
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hd : 0 < Real.sqrt t + ‖x‖ := add_pos_of_pos_of_nonneg hq (norm_nonneg x)
  have hrp : (‖x‖ + Real.sqrt t) ^ (-3 : ℝ) = ((Real.sqrt t + ‖x‖) ^ 3)⁻¹ := by
    rw [add_comm, Real.rpow_neg hd.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  -- the first derivative
  have h1 : |if j = k then fderiv ℝ (heatKernel t) x (basisVec l) else 0|
      ≤ C * ((Real.sqrt t + ‖x‖) ^ 3)⁻¹ := by
    split_ifs with hjk
    · have h2 := oseen_norm_iteratedFDeriv_le hC (n := 1) (by norm_num) ht x
      rw [norm_iteratedFDeriv_one] at h2
      have h3 : |fderiv ℝ (heatKernel t) x (basisVec l)| ≤ ‖fderiv ℝ (heatKernel t) x‖ := by
        have := (fderiv ℝ (heatKernel t) x).le_opNorm (basisVec l)
        rwa [norm_basisVec, mul_one, Real.norm_eq_abs] at this
      refine h3.trans (h2.trans (mul_le_mul_of_nonneg_left ?_ hC0.le))
      rw [pow_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h4 : Real.sqrt t ^ 2 * (Real.sqrt t)⁻¹ = Real.sqrt t := by field_simp
      have h5 : ((Real.sqrt t + ‖x‖) ^ 3)⁻¹ * (Real.sqrt t + ‖x‖) ^ 4 = Real.sqrt t + ‖x‖ := by
        field_simp
      rw [h4, h5]
      exact le_add_of_nonneg_right (norm_nonneg x)
    · rw [abs_zero]
      positivity
  -- the time integral of the third derivative
  obtain ⟨hi, he⟩ := oseen_integral_bound (norm_nonneg x) ht
  have h2 : |∫ s in Ioi t, oseenThird j k l s x| ≤ C * ((Real.sqrt t + ‖x‖) ^ 3)⁻¹ := by
    have hb : ∀ᵐ s ∂(volume.restrict (Ioi t)), ‖oseenThird j k l s x‖
        ≤ C * ((Real.sqrt s)⁻¹ * ((Real.sqrt s + ‖x‖) ^ 4)⁻¹) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_)
      have hs0 : 0 < s := ht.trans hs
      have hqs : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
      have h3 := oseen_norm_iteratedFDeriv_le hC (n := 3) le_rfl hs0 x
      have h4 : Real.sqrt s ^ 2 * (Real.sqrt s)⁻¹ ^ 3 = (Real.sqrt s)⁻¹ := by field_simp
      rw [h4] at h3
      rw [Real.norm_eq_abs]
      exact (oseen_abs_apply_le j k l _).trans h3
    have h3 := norm_integral_le_of_norm_le (hi.const_mul C) hb
    rw [integral_const_mul, he, Real.norm_eq_abs] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  rw [oseenKernel_eq, hrp]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ C * ((Real.sqrt t + ‖x‖) ^ 3)⁻¹ + C * ((Real.sqrt t + ‖x‖) ^ 3)⁻¹ := add_le_add h1 h2
    _ = 2 * C * ((Real.sqrt t + ‖x‖) ^ 3)⁻¹ := by ring

/-! ### Scaling and measurability of the Oseen kernel -/

lemma oseenThird_eq (j k l : Fin 2) {s : ℝ} (hs : 0 < s) (x : Plane) :
    oseenThird j k l s x = s⁻¹ * ((Real.sqrt s)⁻¹ ^ 3 *
      oseenThird j k l 1 ((Real.sqrt s)⁻¹ • x)) := by
  unfold oseenThird
  rw [oseen_iteratedFDeriv_eq 3 hs x]
  rfl

lemma oseenFirst_eq (l : Fin 2) {s : ℝ} (hs : 0 < s) (x : Plane) :
    fderiv ℝ (heatKernel s) x (basisVec l) = s⁻¹ * ((Real.sqrt s)⁻¹ *
      fderiv ℝ (heatKernel 1) ((Real.sqrt s)⁻¹ • x) (basisVec l)) := by
  have h := oseen_iteratedFDeriv_eq 1 hs x
  have h2 := congrArg (fun M : Plane [×1]→L[ℝ] ℝ => M fun _ => basisVec l) h
  rw [pow_one] at h2
  change iteratedFDeriv ℝ 1 (heatKernel s) x (fun _ => basisVec l) = s⁻¹ * ((Real.sqrt s)⁻¹ *
    iteratedFDeriv ℝ 1 (heatKernel 1) ((Real.sqrt s)⁻¹ • x) (fun _ => basisVec l)) at h2
  rwa [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at h2

theorem oseenKernel_scale (j k l : Fin 2) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x : Plane) :
    oseenKernel j k l (c ^ 2 * t) (c • x) = (c ^ 3)⁻¹ * oseenKernel j k l t x := by
  have hsq : ∀ s : ℝ, Real.sqrt (c ^ 2 * s) = c * Real.sqrt s := fun s => by
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hpt : ∀ s : ℝ, (Real.sqrt (c ^ 2 * s))⁻¹ • c • x = (Real.sqrt s)⁻¹ • x := fun s => by
    rw [hsq, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  have h1 : fderiv ℝ (heatKernel (c ^ 2 * t)) (c • x) (basisVec l)
      = (c ^ 3)⁻¹ * fderiv ℝ (heatKernel t) x (basisVec l) := by
    rw [oseenFirst_eq l (mul_pos hc2 ht), oseenFirst_eq l ht x, hpt, hsq, mul_inv, mul_inv]
    have : (c ^ 3)⁻¹ = (c ^ 2)⁻¹ * c⁻¹ := by rw [← mul_inv]; congr 1
    rw [this]
    ring
  have h2 : ∫ s in Ioi (c ^ 2 * t), oseenThird j k l s (c • x)
      = (c ^ 3)⁻¹ * ∫ s in Ioi t, oseenThird j k l s x := by
    rw [← integral_comp_mul_left_Ioi' (fun s => oseenThird j k l s (c • x)) t hc2, smul_eq_mul,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := ht.trans hs
    rw [oseenThird_eq j k l (mul_pos hc2 hs0), oseenThird_eq j k l hs0 x, hpt, hsq, mul_inv,
      mul_inv, mul_pow]
    have : (c ^ 3)⁻¹ = c⁻¹ ^ 3 := (inv_pow c 3).symm
    rw [this]
    linear_combination (c⁻¹ ^ 3 * s⁻¹ * (Real.sqrt s)⁻¹ ^ 3
      * oseenThird j k l 1 ((Real.sqrt s)⁻¹ • x)) * mul_inv_cancel₀ hc2.ne'
  rw [oseenKernel_eq, oseenKernel_eq, h2, mul_add]
  congr 1
  split_ifs
  · exact h1
  · rw [mul_zero]

lemma oseen_continuous_iteratedFDeriv (n : ℕ) :
    Continuous (iteratedFDeriv ℝ n (heatKernel 1)) :=
  (oseen_contDiff 1).continuous_iteratedFDeriv (by exact_mod_cast le_top)

lemma oseen_continuous_third_unit (j k l : Fin 2) : Continuous (oseenThird j k l 1) := by
  have h : Continuous (iteratedFDeriv ℝ 3 (heatKernel 1)) := oseen_continuous_iteratedFDeriv 3
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => Plane) ℝ
    ![basisVec l, basisVec j, basisVec k]).continuous.comp h

lemma oseen_continuous_first_unit (l : Fin 2) :
    Continuous fun x => fderiv ℝ (heatKernel 1) x (basisVec l) :=
  ((oseen_contDiff 1).continuous_fderiv (by simp)).clm_apply continuous_const

lemma oseen_measurable_dilate {f : Plane → ℝ} (hf : Continuous f) :
    Measurable fun z : ℝ × Plane => f ((Real.sqrt z.1)⁻¹ • z.2) :=
  hf.measurable.comp ((Real.continuous_sqrt.measurable.comp measurable_fst).inv.smul measurable_snd)

theorem measurable_oseenKernel (j k l : Fin 2) :
    Measurable fun z : ℝ × Plane =>
      (Ioi (0 : ℝ)).indicator (fun t => oseenKernel j k l t z.2) z.1 := by
  have hsqrt : Measurable fun z : ℝ × Plane => (Real.sqrt z.1)⁻¹ :=
    (Real.continuous_sqrt.measurable.comp measurable_fst).inv
  let K : ℝ × Plane → ℝ := fun z =>
    z.1⁻¹ * ((Real.sqrt z.1)⁻¹ ^ 3 * oseenThird j k l 1 ((Real.sqrt z.1)⁻¹ • z.2))
  let L : ℝ × Plane → ℝ := fun z =>
    z.1⁻¹ * ((Real.sqrt z.1)⁻¹ * fderiv ℝ (heatKernel 1) ((Real.sqrt z.1)⁻¹ • z.2) (basisVec l))
  have hK : Measurable K := measurable_fst.inv.mul ((hsqrt.pow_const 3).mul
    (oseen_measurable_dilate (oseen_continuous_third_unit j k l)))
  have hL : Measurable L := measurable_fst.inv.mul (hsqrt.mul
    (oseen_measurable_dilate (oseen_continuous_first_unit l)))
  let H : (ℝ × Plane) × ℝ → ℝ := fun w =>
    {w : (ℝ × Plane) × ℝ | w.1.1 < w.2}.indicator (fun w => K (w.2, w.1.2)) w
  have hH : Measurable H :=
    (hK.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator
      (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd)
  have hI : Measurable fun z : ℝ × Plane => ∫ s, H (z, s) :=
    (hH.stronglyMeasurable.integral_prod_right').measurable
  have he : (fun z : ℝ × Plane =>
      (Ioi (0 : ℝ)).indicator (fun t => oseenKernel j k l t z.2) z.1)
      = {z : ℝ × Plane | 0 < z.1}.indicator
          (fun z => (if j = k then L z else 0) + ∫ s, H (z, s)) := by
    funext z
    by_cases hz : 0 < z.1
    · rw [indicator_of_mem (mem_Ioi.2 hz), indicator_of_mem (show z ∈ {z : ℝ × Plane | 0 < z.1}
        from hz), oseenKernel_eq]
      congr 1
      · split_ifs
        · exact oseenFirst_eq l hz z.2
        · rfl
      · rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        by_cases hs : z.1 < s
        · simp only [H]
          rw [indicator_of_mem (mem_Ioi.2 hs), indicator_of_mem
            (show (z, s) ∈ {w : (ℝ × Plane) × ℝ | w.1.1 < w.2} from hs)]
          exact oseenThird_eq j k l (hz.trans hs) z.2
        · simp only [H]
          rw [indicator_of_notMem (fun h => hs (mem_Ioi.1 h)), indicator_of_notMem
            (show (z, s) ∉ {w : (ℝ × Plane) × ℝ | w.1.1 < w.2} from hs)]
    · rw [indicator_of_notMem (fun h => hz (mem_Ioi.1 h)), indicator_of_notMem
        (show z ∉ {z : ℝ × Plane | 0 < z.1} from hz)]
  rw [he]
  refine Measurable.indicator (Measurable.add ?_ hI)
    (measurableSet_lt measurable_const measurable_fst)
  split_ifs
  · exact hL
  · exact measurable_const

/-! ### The mass of the heat kernel -/

theorem integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x, heatKernel t x = 1 := by
  have hpi := Real.pi_pos
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane)
    (show 0 < (4 * t)⁻¹ by positivity)
  have hdim : (Module.finrank ℝ Plane / 2 : ℝ) = 1 := by
    rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin]
    norm_num
  rw [hdim, Real.rpow_one] at h
  unfold heatKernel
  rw [integral_const_mul]
  have he : (fun x : Plane => Real.exp (-‖x‖ ^ 2 / (4 * t)))
      = fun x : Plane => Real.exp (-(4 * t)⁻¹ * ‖x‖ ^ 2) := by
    funext x
    congr 1
    rw [div_eq_mul_inv]
    ring
  rw [he, h]
  field_simp

theorem integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t) volume := by
  by_contra hn
  have h := integral_heatKernel ht
  rw [integral_undef hn] at h
  exact zero_ne_one h

end NestedVortices
