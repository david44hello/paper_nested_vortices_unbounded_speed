-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.MildWeights
public import NestedVortices.Calculus

/-!
# Mild solutions with compactly supported data have finite energy

The solution first gets the decay `(1 + |x|)^{-3/4}` from the weighted estimates. The quadratic term
then decays like `(1 + |x|)^{-3/2}`, and the integral equation gives the decay `(1 + |x|)^{-5/4}` of
the solution, whose square is integrable over the plane.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

lemma mildL2_one_add_le (x y : Plane) : 1 + ‖x‖ ≤ (1 + ‖y‖) * (1 + ‖x - y‖) := by
  have h1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc ‖x‖ = ‖y + (x - y)‖ := by congr 1; abel
      _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
  nlinarith only [h1, mul_nonneg (norm_nonneg y) (norm_nonneg (x - y))]

lemma mildL2_rpow_le (x y : Plane) {p : ℝ} (hp : 0 ≤ p) :
    (1 + ‖x‖) ^ p ≤ (1 + ‖y‖) ^ p * (1 + ‖x - y‖) ^ p := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (mildL2_one_add_le x y) hp

/-- The data are bounded by every negative power of `1 + |x|`. -/
lemma mildL2_data_le {v : Plane → Plane} {M r p : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hv : ∀ x, ‖v x‖ ≤ M) (hs : ∀ x, r < ‖x‖ → v x = 0) (y : Plane) :
    ‖v y‖ ≤ M * (1 + r) ^ p * (1 + ‖y‖) ^ (-p) := by
  have hy : 0 < 1 + ‖y‖ := by positivity
  rcases le_or_gt ‖y‖ r with h | h
  · refine (hv y).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right hM ?_
    rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hy p)]
    exact Real.rpow_le_rpow hy.le (by linarith only [h]) hp
  · rw [hs y h, norm_zero]
    positivity

/-- The integral term of one component. -/
def duhamelIntegrand (ν : ℝ) (u : ℝ → Plane → Plane) (t : ℝ) (x : Plane) (j : Fin 2) (s : ℝ)
    (y : Plane) : ℝ :=
  ∑ k, ∑ l, oseenKernel j k l (ν * (t - s)) (x - y) * (u s y k * u s y l)

lemma mildL2_component_le {ν : ℝ} {u₀ : Plane → Plane} {u : ℝ → Plane → Plane}
    (h : IsMildSolution ν u₀ u) {t : ℝ} (ht : 0 < t) (x : Plane) (j : Fin 2) :
    |u t x j| ≤ |∫ y, heatKernel (ν * t) (x - y) * u₀ y j|
      + |∫ s in Ioo 0 t, ∫ y, duhamelIntegrand ν u t x j s y| := by
  rw [h.integral_equation t ht x j]
  exact abs_sub _ _

lemma mildL2_integrand_le {C ν : ℝ} (hν : 0 < ν)
    (hC : ∀ (j k l : Fin 2) (t : ℝ), 0 < t → ∀ x : Plane,
      |oseenKernel j k l t x| ≤ C * (‖x‖ + Real.sqrt t) ^ (-3 : ℝ))
    (u : ℝ → Plane → Plane) {t s : ℝ} (hs : s < t) (x y : Plane) (j : Fin 2) :
    |duhamelIntegrand ν u t x j s y|
      ≤ 4 * C * (‖x - y‖ + Real.sqrt (ν * (t - s))) ^ (-3 : ℝ) * ‖u s y‖ ^ 2 := by
  refine mildWeight_tensor_le hC j (mul_pos hν (sub_pos.2 hs)) (x - y) fun k l => ?_
  rw [abs_mul, pow_two]
  exact mul_le_mul (norm_apply_le _ _) (norm_apply_le _ _) (abs_nonneg _) (norm_nonneg _)

/-- The first decay estimate. -/
lemma mildL2_first_decay {ν : ℝ} (hν : 0 < ν) {u₀ : Plane → Plane} {u : ℝ → Plane → Plane}
    (h : IsMildSolution ν u₀ u) {r : ℝ} (hr : 0 ≤ r) (hs : ∀ x, r < ‖x‖ → u₀ x = 0) (T : ℝ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ C₁ * (1 + ‖x‖) ^ (-(3 / 4) : ℝ) := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound (max T 0)
  have hM' : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M := fun t ht x =>
    hM t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩ x
  have hu₀ : ∀ x, ‖u₀ x‖ ≤ M := fun x => by
    rw [← h.initial]
    exact hM 0 ⟨le_rfl, le_max_right _ _⟩ x
  obtain ⟨C, hC0, hC⟩ := exists_abs_oseenKernel_le
  obtain ⟨H, hH1, hH⟩ := mildWeight_heat hν T
  obtain ⟨κ, hκ, hD⟩ := mildWeight_duhamel (T := T) hν (N := 4 * C * M) (by positivity)
  let A : ℝ := M * (1 + r) ^ (3 / 4 : ℝ)
  have hA : 0 ≤ A := by positivity
  have hHA : 0 ≤ 2 * (H * A) := by positivity
  refine ⟨2 * (2 * (H * A)) * Real.exp (κ * T), by positivity, fun t ht x => ?_⟩
  -- the truncated weight
  let L : ℝ := (1 + ‖x‖) ^ (3 / 4 : ℝ)
  have hL : 1 ≤ L := Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg x)) (by norm_num)
  let W : Plane → ℝ := fun y => min ((1 + ‖y‖) ^ (3 / 4 : ℝ)) L
  have hW1 : ∀ y, 1 ≤ W y := fun y =>
    le_min (Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg y)) (by norm_num)) hL
  have hW0 : ∀ y, 0 < W y := fun y => one_pos.trans_le (hW1 y)
  have hwt : ∀ y, 0 ≤ (W y)⁻¹ := fun y => (inv_pos.2 (hW0 y)).le
  have hsub : ∀ y z, (W z)⁻¹ ≤ (W y)⁻¹ * (1 + ‖y - z‖) ^ (3 / 4 : ℝ) := by
    intro y z
    have hb : 1 ≤ (1 + ‖y - z‖) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
    have h1 : W y ≤ W z * (1 + ‖y - z‖) ^ (3 / 4 : ℝ) := by
      rcases min_choice ((1 + ‖z‖) ^ (3 / 4 : ℝ)) L with h2 | h2
      · change W y ≤ min ((1 + ‖z‖) ^ (3 / 4 : ℝ)) L * _
        rw [h2]
        exact (min_le_left _ _).trans (mildL2_rpow_le y z (by norm_num))
      · change W y ≤ min ((1 + ‖z‖) ^ (3 / 4 : ℝ)) L * _
        rw [h2]
        exact (min_le_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans hL) hb)
    rw [inv_mul_eq_div, le_div_iff₀ (hW0 y), inv_mul_eq_div, div_le_iff₀ (hW0 z), mul_comm _ (W z)]
    exact h1
  have hsub' : ∀ y z, (W z)⁻¹ ≤ (W y)⁻¹ * (1 + ‖y - z‖) ^ (5 / 4 : ℝ) := fun y z =>
    (hsub y z).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)) (hwt y))
  have hdata : ∀ y, ‖u₀ y‖ ≤ A * (W y)⁻¹ := by
    intro y
    refine (mildL2_data_le (p := 3 / 4) hM0 hr (by norm_num) hu₀ hs y).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [Real.rpow_neg (by positivity)]
    exact inv_anti₀ (hW0 y) (min_le_left _ _)
  have hiter := mildWeight_iterate (D := fun s y => ‖u s y‖) (wt := fun y => (W y)⁻¹) (κ := κ)
    (A := 2 * (H * A)) (S₀ := M * L) (T := T) hHA (by positivity) hwt
    (fun s hs' y => by
      have h1 : 1 ≤ Real.exp (κ * s) := Real.one_le_exp (mul_nonneg hκ.le hs'.1)
      have h2 : 1 ≤ L * (W y)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (hW0 y)]
        exact min_le_right _ _
      calc ‖u s y‖ ≤ M * 1 := by rw [mul_one]; exact hM' s hs' y
        _ ≤ M * (Real.exp (κ * s) * (L * (W y)⁻¹)) :=
          mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h1 h2) hM0
        _ = M * L * Real.exp (κ * s) * (W y)⁻¹ := by ring)
    (fun S hS hb s hs' y => by
      have he : 1 ≤ Real.exp (κ * s) := Real.one_le_exp (mul_nonneg hκ.le hs'.1)
      have hcomp : ∀ j, |u s y j| ≤ (H * A + S / 4) * Real.exp (κ * s) * (W y)⁻¹ := by
        intro j
        rcases hs'.1.eq_or_lt with h0 | h0
        · rw [← h0, h.initial, mul_zero, Real.exp_zero, mul_one]
          refine (norm_apply_le _ _).trans ((hdata y).trans
            (mul_le_mul_of_nonneg_right ?_ (hwt y)))
          have h1 : A ≤ H * A := le_mul_of_one_le_left hA hH1
          linarith only [h1, hS]
        · have h1 := hH (fun y => (W y)⁻¹) hwt hsub' s ⟨h0, hs'.2⟩ y (fun z => u₀ z j) A hA
            fun z => (norm_apply_le _ _).trans (hdata z)
          have h2 := hD (fun y => (W y)⁻¹) hwt hsub s ⟨h0, hs'.2⟩ y S
            (duhamelIntegrand ν u s y j) hS fun σ hσ z => by
              have h3 := mildL2_integrand_le hν hC u hσ.2 y z j
              have hσT : σ ∈ Icc 0 T := ⟨hσ.1.le, hσ.2.le.trans hs'.2⟩
              have h4 : ‖u σ z‖ ^ 2 ≤ M * (S * Real.exp (κ * σ) * (W z)⁻¹) := by
                rw [pow_two]
                exact mul_le_mul (hM' σ hσT z) (hb σ hσT z) (norm_nonneg _) hM0
              have h5 : 0 ≤ 4 * C * (‖y - z‖ + Real.sqrt (ν * (s - σ))) ^ (-3 : ℝ) :=
                mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
              refine h3.trans ((mul_le_mul_of_nonneg_left h4 h5).trans (le_of_eq ?_))
              ring
          have h6 : H * A * (W y)⁻¹ ≤ H * A * Real.exp (κ * s) * (W y)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) he) (hwt y)
          calc |u s y j| ≤ _ := mildL2_component_le h h0 y j
            _ ≤ H * A * (W y)⁻¹ + S / 4 * Real.exp (κ * s) * (W y)⁻¹ := add_le_add h1 h2
            _ ≤ H * A * Real.exp (κ * s) * (W y)⁻¹ + S / 4 * Real.exp (κ * s) * (W y)⁻¹ :=
              add_le_add h6 le_rfl
            _ = _ := by ring
      calc ‖u s y‖ ≤ |u s y 0| + |u s y 1| := mildWeight_norm_le _
        _ ≤ (H * A + S / 4) * Real.exp (κ * s) * (W y)⁻¹
            + (H * A + S / 4) * Real.exp (κ * s) * (W y)⁻¹ := add_le_add (hcomp 0) (hcomp 1)
        _ = _ := by ring)
    t ht x
  have hWx : (W x)⁻¹ = (1 + ‖x‖) ^ (-(3 / 4) : ℝ) := by
    rw [Real.rpow_neg (by positivity)]
    congr 1
    exact min_self _
  rw [hWx] at hiter
  refine hiter.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Real.rpow_nonneg (by positivity) _))
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hκ.le)

/-- The convolution of the kernel with `(1 + |y|)^{-3/2}`, pointwise. -/
lemma mildL2_split {σ : ℝ} (hσ : 0 < σ) (x y : Plane) :
    (1 + ‖x‖) ^ (5 / 4 : ℝ)
        * ((‖x - y‖ + σ) ^ (-3 : ℝ) * ((1 + ‖y‖) ^ (-(3 / 4) : ℝ)) ^ 2)
      ≤ 4 * ((‖x - y‖ + σ) ^ (-3 : ℝ) + (‖x - y‖ + σ) ^ (-(7 / 2) : ℝ)
        + (1 + ‖y‖) ^ (-3 : ℝ)) := by
  let a : ℝ := ‖x - y‖ + σ
  let b : ℝ := 1 + ‖y‖
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (norm_nonneg y)
  have hxab : 1 + ‖x‖ ≤ b + a := by
    have h1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
      calc ‖x‖ = ‖y + (x - y)‖ := by congr 1; abel
        _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
    simp only [a, b]
    linarith only [h1, hσ]
  have hpow : (1 + ‖x‖) ^ (5 / 4 : ℝ) ≤ 4 * (b ^ (5 / 4 : ℝ) + a ^ (5 / 4 : ℝ)) := by
    have h1 : 1 + ‖x‖ ≤ 2 * max a b := by
      linarith only [hxab, le_max_left a b, le_max_right a b]
    have hm : 0 ≤ max a b := ha.le.trans (le_max_left _ _)
    have h2 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h3 : (max a b) ^ (5 / 4 : ℝ) ≤ b ^ (5 / 4 : ℝ) + a ^ (5 / 4 : ℝ) := by
      rcases max_choice a b with h4 | h4
      · rw [h4]
        exact le_add_of_nonneg_left (by positivity)
      · rw [h4]
        exact le_add_of_nonneg_right (by positivity)
    calc (1 + ‖x‖) ^ (5 / 4 : ℝ) ≤ (2 * max a b) ^ (5 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (2 : ℝ) ^ (5 / 4 : ℝ) * (max a b) ^ (5 / 4 : ℝ) := Real.mul_rpow (by norm_num) hm
      _ ≤ 4 * (b ^ (5 / 4 : ℝ) + a ^ (5 / 4 : ℝ)) :=
          mul_le_mul h2 h3 (Real.rpow_nonneg hm _) (by norm_num)
  have hb2 : (b ^ (-(3 / 4) : ℝ)) ^ 2 = b ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
  have h1 : b ^ (5 / 4 : ℝ) * b ^ (-(3 / 2) : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hb]
    exact Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num)
  have h2 : a ^ (5 / 4 : ℝ) * a ^ (-3 : ℝ) = a ^ (-(7 / 4) : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  have h3 : a ^ (-(7 / 4) : ℝ) * a ^ (-(7 / 4) : ℝ) = a ^ (-(7 / 2) : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  have h4 : b ^ (-(3 / 2) : ℝ) * b ^ (-(3 / 2) : ℝ) = b ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hb]
    norm_num
  have hp : 0 ≤ a ^ (-(7 / 4) : ℝ) := by positivity
  have hq : 0 ≤ b ^ (-(3 / 2) : ℝ) := by positivity
  have hr : 0 ≤ a ^ (-3 : ℝ) := by positivity
  change (1 + ‖x‖) ^ (5 / 4 : ℝ) * (a ^ (-3 : ℝ) * (b ^ (-(3 / 4) : ℝ)) ^ 2)
    ≤ 4 * (a ^ (-3 : ℝ) + a ^ (-(7 / 2) : ℝ) + b ^ (-3 : ℝ))
  rw [hb2]
  calc (1 + ‖x‖) ^ (5 / 4 : ℝ) * (a ^ (-3 : ℝ) * b ^ (-(3 / 2) : ℝ))
      ≤ 4 * (b ^ (5 / 4 : ℝ) + a ^ (5 / 4 : ℝ)) * (a ^ (-3 : ℝ) * b ^ (-(3 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow (mul_nonneg hr hq)
    _ = 4 * (a ^ (-3 : ℝ) * (b ^ (5 / 4 : ℝ) * b ^ (-(3 / 2) : ℝ))
        + (a ^ (5 / 4 : ℝ) * a ^ (-3 : ℝ)) * b ^ (-(3 / 2) : ℝ)) := by ring
    _ ≤ 4 * (a ^ (-3 : ℝ) + a ^ (-(7 / 2) : ℝ) + b ^ (-3 : ℝ)) := by
        rw [h2, ← h3, ← h4]
        have h5 := mul_le_mul_of_nonneg_left h1 hr
        have h6 := sq_nonneg (a ^ (-(7 / 4) : ℝ) - b ^ (-(3 / 2) : ℝ))
        nlinarith only [h5, h6, mul_nonneg hp hp, mul_nonneg hq hq, mul_nonneg hp hq]

/-- The space integral in the second decay estimate. -/
lemma mildL2_space {σ s : ℝ} (hσ : 0 < σ) (hs : σ ≤ s) (x : Plane) :
    Integrable (fun y : Plane => (‖x - y‖ + σ) ^ (-3 : ℝ) + (‖x - y‖ + σ) ^ (-(7 / 2) : ℝ)
        + (1 + ‖y‖) ^ (-3 : ℝ)) volume ∧
      ∫ y : Plane, ((‖x - y‖ + σ) ^ (-3 : ℝ) + (‖x - y‖ + σ) ^ (-(7 / 2) : ℝ)
        + (1 + ‖y‖) ^ (-3 : ℝ))
        ≤ (1 + s) ^ 2 * (2 * planeInt 3 + planeInt (7 / 2)) * σ ^ (-(3 / 2) : ℝ) := by
  have hs0 : 0 < s := hσ.trans_le hs
  have hone : 1 ≤ 1 + s := by linarith only [hs0]
  obtain ⟨i1, v1⟩ := mildWeight_dilate (p := 3) (by norm_num) hσ x
  obtain ⟨i2, v2⟩ := mildWeight_dilate (p := 7 / 2) (by norm_num) hσ x
  have i3 := mildWeight_integrable (p := 3) (by norm_num)
  have e1 : (fun y : Plane => (‖x - y‖ + σ) ^ (-3 : ℝ))
      = fun y => σ ^ (-3 : ℝ) * (1 + ‖σ⁻¹ • (x - y)‖) ^ (-3 : ℝ) :=
    funext fun y => mildWeight_rpow_eq hσ (x - y) 3
  have e2 : (fun y : Plane => (‖x - y‖ + σ) ^ (-(7 / 2) : ℝ))
      = fun y => σ ^ (-(7 / 2) : ℝ) * (1 + ‖σ⁻¹ • (x - y)‖) ^ (-(7 / 2) : ℝ) :=
    funext fun y => mildWeight_rpow_eq hσ (x - y) (7 / 2)
  have j1 : Integrable (fun y : Plane => (‖x - y‖ + σ) ^ (-3 : ℝ)) volume := by
    rw [e1]; exact i1.const_mul _
  have j2 : Integrable (fun y : Plane => (‖x - y‖ + σ) ^ (-(7 / 2) : ℝ)) volume := by
    rw [e2]; exact i2.const_mul _
  have j12 : Integrable (fun y : Plane => (‖x - y‖ + σ) ^ (-3 : ℝ)
      + (‖x - y‖ + σ) ^ (-(7 / 2) : ℝ)) volume := j1.add j2
  refine ⟨j12.add i3, ?_⟩
  rw [integral_add j12 i3, integral_add j1 j2]
  have w1 : ∫ y : Plane, (‖x - y‖ + σ) ^ (-3 : ℝ) = σ ^ (-1 : ℝ) * planeInt 3 := by
    rw [e1, integral_const_mul, v1, ← mul_assoc, ← Real.rpow_natCast σ 2, ← Real.rpow_add hσ]
    norm_num
  have w2 : ∫ y : Plane, (‖x - y‖ + σ) ^ (-(7 / 2) : ℝ)
      = σ ^ (-(3 / 2) : ℝ) * planeInt (7 / 2) := by
    rw [e2, integral_const_mul, v2, ← mul_assoc, ← Real.rpow_natCast σ 2, ← Real.rpow_add hσ]
    norm_num
  have hP := planeInt_nonneg 3
  have hP' := planeInt_nonneg (7 / 2)
  have hσ3 : 0 ≤ σ ^ (-(3 / 2) : ℝ) := by positivity
  have hle : ∀ p : ℝ, 0 ≤ p → p ≤ 2 → σ ^ p ≤ (1 + s) ^ 2 := by
    intro p hp0 hp
    calc σ ^ p ≤ (1 + s) ^ p := Real.rpow_le_rpow hσ.le (by linarith only [hs]) hp0
      _ ≤ (1 + s) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hone hp
      _ = (1 + s) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have b1 : σ ^ (-1 : ℝ) ≤ (1 + s) ^ 2 * σ ^ (-(3 / 2) : ℝ) := by
    calc σ ^ (-1 : ℝ) = σ ^ (1 / 2 : ℝ) * σ ^ (-(3 / 2) : ℝ) := by
          rw [← Real.rpow_add hσ]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (hle _ (by norm_num) (by norm_num)) hσ3
  have b2 : 1 ≤ (1 + s) ^ 2 * σ ^ (-(3 / 2) : ℝ) := by
    calc (1 : ℝ) = σ ^ (3 / 2 : ℝ) * σ ^ (-(3 / 2) : ℝ) := by
          rw [← Real.rpow_add hσ]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (hle _ (by norm_num) (by norm_num)) hσ3
  have b3 : σ ^ (-(3 / 2) : ℝ) ≤ (1 + s) ^ 2 * σ ^ (-(3 / 2) : ℝ) :=
    le_mul_of_one_le_left hσ3 (one_le_pow₀ hone)
  rw [w1, w2]
  change σ ^ (-1 : ℝ) * planeInt 3 + σ ^ (-(3 / 2) : ℝ) * planeInt (7 / 2) + planeInt 3 ≤ _
  have c1 := mul_le_mul_of_nonneg_right b1 hP
  have c2 := mul_le_mul_of_nonneg_right b2 hP
  have c3 := mul_le_mul_of_nonneg_right b3 hP'
  linarith only [c1, c2, c3]

/-- The second decay estimate. -/
lemma mildL2_second_decay {ν : ℝ} (hν : 0 < ν) {u₀ : Plane → Plane} {u : ℝ → Plane → Plane}
    (h : IsMildSolution ν u₀ u) {r : ℝ} (hr : 0 ≤ r) (hs : ∀ x, r < ‖x‖ → u₀ x = 0) (T : ℝ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ C₂ * (1 + ‖x‖) ^ (-(5 / 4) : ℝ) := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound 0
  have hu₀ : ∀ x, ‖u₀ x‖ ≤ M := fun x => by
    rw [← h.initial]
    exact hM 0 ⟨le_rfl, le_rfl⟩ x
  obtain ⟨C₁, hC₁, hdec⟩ := mildL2_first_decay hν h hr hs T
  obtain ⟨C, hC0, hC⟩ := exists_abs_oseenKernel_le
  obtain ⟨H, hH1, hH⟩ := mildWeight_heat hν T
  let A : ℝ := M * (1 + r) ^ (5 / 4 : ℝ)
  have hA : 0 ≤ A := by positivity
  let W : ℝ := Real.sqrt (ν * T)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  let P : ℝ := (1 + W) ^ 2 * (2 * planeInt 3 + planeInt (7 / 2))
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg zero_le_two (planeInt_nonneg _)) (planeInt_nonneg _))
  let G : ℝ := 16 * C * C₁ ^ 2 * P * ν ^ (-(3 / 4) : ℝ) * Real.exp T
  have hG : 0 ≤ G := by positivity
  let G' : ℝ := G * ((1 / 1) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4))
  have hG' : 0 ≤ G' := mul_nonneg hG (mul_nonneg (by positivity)
    (Real.Gamma_pos_of_pos (by norm_num)).le)
  refine ⟨2 * (H * A + G'), by positivity, fun t ht x => ?_⟩
  let X : ℝ := (1 + ‖x‖) ^ (-(5 / 4) : ℝ)
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hX : 0 < X := Real.rpow_pos_of_pos hx _
  have hXinv : X * (1 + ‖x‖) ^ (5 / 4 : ℝ) = 1 := by
    simp only [X]
    rw [← Real.rpow_add hx]
    norm_num
  have hcomp : ∀ j, |u t x j| ≤ (H * A + G') * X := by
    intro j
    have h1 : |∫ y, heatKernel (ν * t) (x - y) * u₀ y j| ≤ H * A * X := by
      refine hH (fun y => (1 + ‖y‖) ^ (-(5 / 4) : ℝ)) (fun y => by positivity) (fun y z => ?_)
        t ht x (fun z => u₀ z j) A hA fun z => (norm_apply_le _ _).trans
          (mildL2_data_le (p := 5 / 4) hM0 hr (by norm_num) hu₀ hs z)
      have hy : 0 < 1 + ‖y‖ := by positivity
      have hz : 0 < 1 + ‖z‖ := by positivity
      rw [Real.rpow_neg hy.le, Real.rpow_neg hz.le, inv_mul_eq_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hy _), inv_mul_eq_div,
        div_le_iff₀ (Real.rpow_pos_of_pos hz _), mul_comm _ ((1 + ‖z‖) ^ (5 / 4 : ℝ))]
      exact mildL2_rpow_le y z (by norm_num)
    obtain ⟨hti, htle⟩ := mildWeight_time (a := 1 / 4) (κ := 1) (by norm_num) one_pos t
    have hinner : ∀ s ∈ Ioo 0 t, ‖∫ y, duhamelIntegrand ν u t x j s y‖
        ≤ X * G * ((t - s) ^ ((1 : ℝ) / 4 - 1) * Real.exp (-(1 * (t - s)))) := by
      intro s hs'
      have hts : 0 < t - s := sub_pos.2 hs'.2
      let σ : ℝ := Real.sqrt (ν * (t - s))
      have hσ : 0 < σ := Real.sqrt_pos.2 (mul_pos hν hts)
      have hσW : σ ≤ W := Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (by linarith only [hs'.1, ht.2]) hν.le)
      obtain ⟨hsi, hsv⟩ := mildL2_space hσ hσW x
      have hpt : ∀ y, ‖duhamelIntegrand ν u t x j s y‖
          ≤ 16 * C * C₁ ^ 2 * X * ((‖x - y‖ + σ) ^ (-3 : ℝ) + (‖x - y‖ + σ) ^ (-(7 / 2) : ℝ)
            + (1 + ‖y‖) ^ (-3 : ℝ)) := by
        intro y
        rw [Real.norm_eq_abs]
        have h2 := mildL2_integrand_le hν hC u hs'.2 x y j
        have h3 := hdec s ⟨hs'.1.le, hs'.2.le.trans ht.2⟩ y
        have h4 : ‖u s y‖ ^ 2 ≤ C₁ ^ 2 * ((1 + ‖y‖) ^ (-(3 / 4) : ℝ)) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) h3 2
        have h5 : 0 ≤ (‖x - y‖ + σ) ^ (-3 : ℝ) := Real.rpow_nonneg (by positivity) _
        have h6 := mildL2_split hσ x y
        calc |duhamelIntegrand ν u t x j s y|
            ≤ 4 * C * (‖x - y‖ + σ) ^ (-3 : ℝ) * ‖u s y‖ ^ 2 := h2
          _ ≤ 4 * C * (‖x - y‖ + σ) ^ (-3 : ℝ)
              * (C₁ ^ 2 * ((1 + ‖y‖) ^ (-(3 / 4) : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left h4 (mul_nonneg (by positivity) h5)
          _ = 4 * C * C₁ ^ 2 * X * ((1 + ‖x‖) ^ (5 / 4 : ℝ)
              * ((‖x - y‖ + σ) ^ (-3 : ℝ) * ((1 + ‖y‖) ^ (-(3 / 4) : ℝ)) ^ 2)) := by
              linear_combination (-(4 * C * (‖x - y‖ + σ) ^ (-3 : ℝ)
                * (C₁ ^ 2 * ((1 + ‖y‖) ^ (-(3 / 4) : ℝ)) ^ 2))) * hXinv
          _ ≤ 4 * C * C₁ ^ 2 * X * (4 * ((‖x - y‖ + σ) ^ (-3 : ℝ)
              + (‖x - y‖ + σ) ^ (-(7 / 2) : ℝ) + (1 + ‖y‖) ^ (-3 : ℝ))) :=
              mul_le_mul_of_nonneg_left h6 (by positivity)
          _ = _ := by ring
      have h2 := norm_integral_le_of_norm_le (hsi.const_mul _) (ae_of_all _ hpt)
      rw [integral_const_mul] at h2
      refine h2.trans ((mul_le_mul_of_nonneg_left hsv (by positivity)).trans ?_)
      have h3 : σ ^ (-(3 / 2) : ℝ) = ν ^ (-(3 / 4) : ℝ) * (t - s) ^ ((1 : ℝ) / 4 - 1) := by
        simp only [σ]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hν hts).le,
          Real.mul_rpow hν.le hts.le]
        norm_num
      have h4 : 1 ≤ Real.exp T * Real.exp (-(1 * (t - s))) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith only [hs'.1, ht.2])
      have h5 : 0 ≤ 16 * C * C₁ ^ 2 * X * (P * (ν ^ (-(3 / 4) : ℝ)
          * (t - s) ^ ((1 : ℝ) / 4 - 1))) := by positivity
      rw [h3]
      calc 16 * C * C₁ ^ 2 * X * ((1 + W) ^ 2 * (2 * planeInt 3 + planeInt (7 / 2))
            * (ν ^ (-(3 / 4) : ℝ) * (t - s) ^ ((1 : ℝ) / 4 - 1)))
          = 16 * C * C₁ ^ 2 * X * (P * (ν ^ (-(3 / 4) : ℝ) * (t - s) ^ ((1 : ℝ) / 4 - 1))) := rfl
        _ ≤ 16 * C * C₁ ^ 2 * X * (P * (ν ^ (-(3 / 4) : ℝ) * (t - s) ^ ((1 : ℝ) / 4 - 1)))
            * (Real.exp T * Real.exp (-(1 * (t - s)))) := le_mul_of_one_le_right h5 h4
        _ = _ := by
            simp only [G]
            ring
    have h2 := norm_integral_le_of_norm_le (hti.const_mul (X * G))
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hinner))
    rw [integral_const_mul, Real.norm_eq_abs] at h2
    have h3 : |∫ s in Ioo 0 t, ∫ y, duhamelIntegrand ν u t x j s y| ≤ G' * X := by
      refine h2.trans ((mul_le_mul_of_nonneg_left htle (mul_nonneg hX.le hG)).trans (le_of_eq ?_))
      simp only [G']
      ring
    calc |u t x j| ≤ _ := mildL2_component_le h ht.1 x j
      _ ≤ H * A * X + G' * X := add_le_add h1 h3
      _ = _ := by ring
  calc ‖u t x‖ ≤ |u t x 0| + |u t x 1| := mildWeight_norm_le _
    _ ≤ (H * A + G') * X + (H * A + G') * X := add_le_add (hcomp 0) (hcomp 1)
    _ = 2 * (H * A + G') * X := by ring

/-- A mild solution with bounded, compactly supported data decays in space, so its energy is bounded
on bounded time intervals. -/
theorem IsMildSolution.exists_energy_bound {ν : ℝ} (hν : 0 < ν) {u₀ : Plane → Plane}
    {u : ℝ → Plane → Plane} (h : IsMildSolution ν u₀ u) (hc : HasCompactSupport u₀) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, eLpNorm (u t) 2 volume ≤ ENNReal.ofReal B := by
  obtain ⟨r₀, hr₀⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Plane)
  have hs : ∀ x, max r₀ 0 < ‖x‖ → u₀ x = 0 := by
    intro x hx
    by_contra hne
    have h1 := hr₀ (subset_tsupport u₀ hne)
    rw [mem_closedBall_zero_iff] at h1
    exact absurd ((le_max_left r₀ 0).trans_lt hx) (not_lt.2 h1)
  obtain ⟨C₂, hC₂, hdec⟩ := mildL2_second_decay hν h (le_max_right r₀ 0) hs T
  have hcont : ∀ t, 0 ≤ t → Continuous (u t) := fun t ht =>
    (h.mem_space t ht).uniformContinuous.continuous
  have hc0 : Continuous u₀ := by
    rw [← h.initial]
    exact hcont 0 le_rfl
  have hm0 : MemLp u₀ 2 volume := hc0.memLp_of_hasCompactSupport hc
  have hj := mildWeight_integrable (p := 5 / 2) (by norm_num)
  let B : ℝ := C₂ * Real.sqrt (planeInt (5 / 2))
  have hB : 0 ≤ B := mul_nonneg hC₂ (Real.sqrt_nonneg _)
  refine ⟨max B (eLpNorm u₀ 2 volume).toReal, le_max_of_le_left hB, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, h.initial]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    exact (ENNReal.ofReal_toReal hm0.eLpNorm_ne_top).symm
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hsq : ∀ x, ‖u t x‖ ^ 2 ≤ C₂ ^ 2 * (1 + ‖x‖) ^ (-(5 / 2) : ℝ) := by
      intro x
      have hx : 0 < 1 + ‖x‖ := by positivity
      have h1 : ((1 + ‖x‖) ^ (-(5 / 4) : ℝ)) ^ 2 = (1 + ‖x‖) ^ (-(5 / 2) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        norm_num
      calc ‖u t x‖ ^ 2 ≤ (C₂ * (1 + ‖x‖) ^ (-(5 / 4) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hdec t ⟨h0, ht.2⟩ x) 2
        _ = _ := by rw [mul_pow, h1]
    have hct := hcont t ht.1
    have hi : Integrable (fun x => ‖u t x‖ ^ 2) volume := by
      refine (hj.const_mul (C₂ ^ 2)).mono' (hct.norm.pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq x
    refine eLpNorm_two_le hct.aestronglyMeasurable hB hi ?_
    calc ∫ x, ‖u t x‖ ^ 2 ≤ ∫ x : Plane, C₂ ^ 2 * (1 + ‖x‖) ^ (-(5 / 2) : ℝ) :=
          integral_mono hi (hj.const_mul _) hsq
      _ = C₂ ^ 2 * planeInt (5 / 2) := integral_const_mul _ _
      _ = B ^ 2 := by
          simp only [B]
          rw [mul_pow, Real.sq_sqrt (planeInt_nonneg _)]

end NestedVortices
