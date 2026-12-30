-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.DerivBounds

/-!
# Proposition 4.2, parts (2) and (3), and the lower bound on a disc
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Unit vectors and alternating sums -/

lemma norm_unitVec_sub_le (a b : ℝ) : ‖unitVec a - unitVec b‖ ≤ min 2 |a - b| := by
  refine le_min ((norm_sub_le _ _).trans (by rw [norm_unitVec, norm_unitVec]; norm_num)) ?_
  have h : ‖unitVec a - unitVec b‖ ^ 2 ≤ |a - b| ^ 2 := by
    have h1 : ‖unitVec a - unitVec b‖ ^ 2 = 2 - 2 * Real.cos (a - b) := by
      rw [norm_sq_eq, Real.cos_sub]; simp
      linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b
    rw [h1, sq_abs]; linarith [Real.one_sub_sq_div_two_le_cos (x := a - b)]
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).1 h

lemma unitVec_natCast_mul_pi (n : ℕ) : unitVec (n * Real.pi) = (-1 : ℝ) ^ n • unitVec 0 := by
  ext i; fin_cases i <;> simp [Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]

/-- An alternating sum with non-increasing non-negative terms lies between zero and its first
term. -/
lemma alternating_sum_mem (n : ℕ) : ∀ c : ℕ → ℝ, (∀ i, i < n → 0 ≤ c i) →
    (∀ i, i + 1 < n → c (i + 1) ≤ c i) → 0 < n →
    0 ≤ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * c i ∧
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * c i ≤ c 0 := by
  induction n with
  | zero => intro c _ _ h; omega
  | succ n ih =>
    intro c hc hd _
    rw [Finset.sum_range_succ']
    have hs : ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * c (i + 1)
        = -∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * c (i + 1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [hs]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [hc 0 (by omega)]
    · obtain ⟨h1, h2⟩ := ih (fun i => c (i + 1)) (fun i hi => hc _ (by omega))
        (fun i hi => hd _ (by omega)) h0
      have h3 := hd 0 (by omega)
      simp only [zero_add] at h2 h3
      constructor <;> simp <;> linarith

/-! ### Centres and coefficients -/

lemma centre_sub_centre {J j m : ℕ} (hjm : j ≤ m) (hm : m ≤ J) (t : ℝ) :
    centre J j t - centre J m t
      = ∑ i ∈ Finset.Ioc j m, ((9 : ℝ) ^ i) • unitVec (angle J i t) := by
  unfold centre
  rw [sub_eq_iff_eq_add, ← Finset.sum_union]
  · congr 1; ext i; simp; omega
  · rw [Finset.disjoint_left]; intro i hi hi'
    rw [Finset.mem_Ioc] at hi hi'; omega

lemma sum_Ioc_pow (j m : ℕ) (h : j ≤ m) :
    ∑ i ∈ Finset.Ioc j m, (9 : ℝ) ^ i = 9 / 8 * 9 ^ m - 9 / 8 * 9 ^ j := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ioc_succ_top (by omega), ih, pow_succ]; ring

lemma norm_centre_sub_le' {J j m : ℕ} (hjm : j ≤ m) (hm : m ≤ J) (t : ℝ) :
    ‖centre J j t - centre J m t‖ ≤ 9 / 8 * 9 ^ m - 9 / 8 * 9 ^ j := by
  rw [centre_sub_centre hjm hm, ← sum_Ioc_pow j m hjm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg (by positivity)]

/-- `|X_j - X_m| ≤ (9/8) ℓ_m` for `j ≤ m`. -/
theorem norm_centre_sub_le {J j m : ℕ} (hjm : j ≤ m) (hm : m ≤ J) (t : ℝ) :
    ‖centre J j t - centre J m t‖ ≤ 9 / 8 * 9 ^ m :=
  (norm_centre_sub_le' hjm hm t).trans (by linarith [show (0 : ℝ) ≤ 9 / 8 * 9 ^ j by positivity])

@[simp] lemma centre_self (J : ℕ) (t : ℝ) : centre J J t = 0 := by simp [centre]

/-- The coefficients `c_i = ∑_{j=i}^J 9^{i-j}` of (4.4). -/
def levelCoeff (J i : ℕ) : ℝ := 9 / 8 - 1 / 8 * (9 ^ i / 9 ^ J)

lemma levelCoeff_eq {J i : ℕ} (h : i ≤ J) :
    ∑ j ∈ Finset.Icc i J, (9 : ℝ) ^ i * ((9 : ℝ) ^ j)⁻¹ = levelCoeff J i := by
  unfold levelCoeff
  induction J, h using Nat.le_induction with
  | base =>
    have : (9 : ℝ) ^ i ≠ 0 := by positivity
    simp [this]; norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
    field_simp; ring

lemma levelCoeff_le (J i : ℕ) : levelCoeff J i ≤ 9 / 8 := by
  unfold levelCoeff
  linarith [show (0 : ℝ) ≤ 1 / 8 * (9 ^ i / 9 ^ J) by positivity]

lemma one_le_levelCoeff {J i : ℕ} (h : i ≤ J) : 1 ≤ levelCoeff J i := by
  unfold levelCoeff
  have : (9 : ℝ) ^ i / 9 ^ J ≤ 1 :=
    (div_le_one (by positivity)).2 (pow_le_pow_right₀ (by norm_num) h)
  linarith

lemma levelCoeff_succ_le (J i : ℕ) : levelCoeff J (i + 1) ≤ levelCoeff J i := by
  unfold levelCoeff
  have : (9 : ℝ) ^ i / 9 ^ J ≤ 9 ^ (i + 1) / 9 ^ J := by
    gcongr <;> norm_num
  linarith

/-- The velocity at a point in the rigid cores of all levels above `k`. -/
lemma sum_core {J k : ℕ} (t : ℝ) (x : Plane) :
    ∑ j ∈ Finset.Ioc k J, ((9 : ℝ) ^ j)⁻¹ • perp (x - centre J j t)
      = ∑ i ∈ Finset.Ioc k J, levelCoeff J i • perp (unitVec (angle J i t))
        + (∑ j ∈ Finset.Ioc k J, ((9 : ℝ) ^ j)⁻¹) • perp (x - centre J k t) := by
  have h1 : ∀ j ∈ Finset.Ioc k J, ((9 : ℝ) ^ j)⁻¹ • perp (x - centre J j t)
      = ∑ i ∈ Finset.Ioc k j, ((9 : ℝ) ^ i * ((9 : ℝ) ^ j)⁻¹) • perp (unitVec (angle J i t))
        + ((9 : ℝ) ^ j)⁻¹ • perp (x - centre J k t) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    have h := centre_sub_centre hj.1.le hj.2 t
    rw [show x - centre J j t = (centre J k t - centre J j t) + (x - centre J k t) by abel, h,
      perp_add, smul_add, perp_sum, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [perp_smul, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm' (s' := fun i => Finset.Icc i J) (t' := Finset.Ioc k J)
    (fun j i => by simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_smul, levelCoeff_eq (Finset.mem_Ioc.1 hi).2]

lemma vortex_of_core (g : Cutoff) {j : ℕ} {y : Plane} (hy : ‖y‖ ≤ 3 / 2 * 9 ^ j) :
    vortex g j y = ((9 : ℝ) ^ j)⁻¹ • perp y :=
  scaledVortex_of_le g _ (by positivity) hy

lemma vortex_of_far (g : Cutoff) {j : ℕ} {y : Plane} (hy : 2 * 9 ^ j ≤ ‖y‖) :
    vortex g j y = 0 :=
  scaledVortex_of_ge g _ (by positivity) hy

lemma norm_vortex_le (g : Cutoff) (j : ℕ) (y : Plane) : ‖vortex g j y‖ ≤ 2 := by
  have := norm_scaledVortex_le_two g (A := ((9 : ℝ) ^ j)⁻¹) (ℓ := 9 ^ j) (by positivity)
    (by positivity) y
  rwa [inv_mul_cancel₀ (by positivity), mul_one] at this

/-- Every point of the disc of level `k` lies in the cores of all higher levels. -/
lemma core_of_disc {J k i : ℕ} (hki : k < i) (hi : i ≤ J) {t : ℝ} {x : Plane}
    (hx : ‖x - centre J k t‖ ≤ 2 * 9 ^ k) : ‖x - centre J i t‖ ≤ 11 / 9 * 9 ^ i := by
  have h1 := norm_centre_sub_le' hki.le hi t
  have h2 : (9 : ℝ) * 9 ^ k ≤ 9 ^ i := by
    calc (9 : ℝ) * 9 ^ k = 9 ^ (k + 1) := by ring
      _ ≤ 9 ^ i := pow_le_pow_right₀ (by norm_num) hki
  calc ‖x - centre J i t‖ = ‖(x - centre J k t) + (centre J k t - centre J i t)‖ := by
        congr 1; abel
    _ ≤ 2 * 9 ^ k + (9 / 8 * 9 ^ i - 9 / 8 * 9 ^ k) := (norm_add_le _ _).trans (add_le_add hx h1)
    _ ≤ 11 / 9 * 9 ^ i := by linarith

/-- If all levels up to `k` other than `k` itself vanish at `x` and `x` lies in the disc of level
`k`, then the velocity is that of the cores up to an error of size `9/4`. -/
lemma nestedFlow_of_level (g : Cutoff) {J k : ℕ} (hk : 1 ≤ k) (hkJ : k ≤ J) {t : ℝ} {x : Plane}
    (hx : ‖x - centre J k t‖ ≤ 2 * 9 ^ k)
    (hlow : ∀ j, 1 ≤ j → j < k → 2 * 9 ^ j < ‖x - centre J j t‖) :
    ‖nestedFlow g J t x
      - ∑ i ∈ Finset.Ioc k J, levelCoeff J i • perp (unitVec (angle J i t))‖ ≤ 9 / 4 := by
  have hsplit : nestedFlow g J t x = vortex g k (x - centre J k t)
      + ∑ j ∈ Finset.Ioc k J, ((9 : ℝ) ^ j)⁻¹ • perp (x - centre J j t) := by
    unfold nestedFlow
    have hset : Finset.Icc 1 J = (Finset.Icc 1 (k - 1) ∪ {k}) ∪ Finset.Ioc k J := by
      ext i; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hset, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · congr 1
      · rw [Finset.sum_eq_zero, zero_add]
        intro j hj
        rw [Finset.mem_Icc] at hj
        exact vortex_of_far g (hlow j hj.1 (by omega)).le
      · refine Finset.sum_congr rfl fun j hj => vortex_of_core g ?_
        rw [Finset.mem_Ioc] at hj
        refine (core_of_disc hj.1 hj.2 hx).trans ?_
        have : (0 : ℝ) < 9 ^ j := by positivity
        linarith
    · rw [Finset.disjoint_left]; intro i hi hi'
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hi hi'; omega
    · rw [Finset.disjoint_left]; intro i hi hi'
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_singleton] at hi hi'
      omega
  rw [hsplit, sum_core]
  have h1 := norm_vortex_le g k (x - centre J k t)
  have h2 : ‖(∑ j ∈ Finset.Ioc k J, ((9 : ℝ) ^ j)⁻¹) • perp (x - centre J k t)‖ ≤ 1 / 4 := by
    rw [norm_smul, norm_perp, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    calc _ ≤ 1 / 8 * ((9 : ℝ) ^ k)⁻¹ * (2 * 9 ^ k) :=
          mul_le_mul (sum_Ioc_inv_pow_le k J) hx (norm_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp; norm_num
  calc _ = ‖vortex g k (x - centre J k t)
        + (∑ j ∈ Finset.Ioc k J, ((9 : ℝ) ^ j)⁻¹) • perp (x - centre J k t)‖ := by
          congr 1; abel
    _ ≤ 2 + 1 / 4 := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 9 / 4 := by norm_num

/-- Either the field vanishes at `x`, or there is a smallest level whose disc contains `x`. -/
lemma exists_smallest_level (g : Cutoff) (J : ℕ) (t : ℝ) (x : Plane) :
    nestedFlow g J t x = 0 ∨ ∃ k, 1 ≤ k ∧ k ≤ J ∧ ‖x - centre J k t‖ ≤ 2 * 9 ^ k ∧
      ∀ j, 1 ≤ j → j < k → 2 * 9 ^ j < ‖x - centre J j t‖ := by
  classical
  by_cases h : ∃ k, 1 ≤ k ∧ k ≤ J ∧ ‖x - centre J k t‖ ≤ 2 * 9 ^ k
  · right
    refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2,
      fun j hj hjk => ?_⟩
    have := Nat.find_min h hjk
    by_contra hcon
    exact this ⟨hj, hjk.le.trans (Nat.find_spec h).2.1, not_lt.1 hcon⟩
  · left
    push Not at h
    unfold nestedFlow
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact vortex_of_far g (h j hj.1 hj.2).le

lemma angularSpeed_nonneg (J i : ℕ) : 0 ≤ angularSpeed J i :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma angularSpeed_le (J i : ℕ) : angularSpeed J i ≤ 9 / 8 * ((9 : ℝ) ^ i)⁻¹ := by
  unfold angularSpeed
  rcases lt_or_ge J i with h | h
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have := levelCoeff_le J i
    rw [← levelCoeff_eq h, ← Finset.mul_sum] at this
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact this

/-- The sum over the levels at the time zero, where the signs alternate. -/
lemma norm_sum_levels_zero_le (J k : ℕ) :
    ‖∑ i ∈ Finset.Ioc k J, levelCoeff J i • perp (unitVec (angle J i 0))‖ ≤ 9 / 8 := by
  have h1 : ∑ i ∈ Finset.Ioc k J, levelCoeff J i • perp (unitVec (angle J i 0))
      = (∑ i ∈ Finset.Ioc k J, (-1 : ℝ) ^ i * levelCoeff J i) • perp (unitVec 0) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [angle, mul_zero, add_zero, unitVec_natCast_mul_pi, perp_smul, smul_smul, mul_comm]
  rw [h1, norm_smul, norm_perp, norm_unitVec, mul_one, Real.norm_eq_abs]
  rcases le_or_gt J k with hJ | hJ
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]; norm_num
  have h2 : ∑ i ∈ Finset.Ioc k J, (-1 : ℝ) ^ i * levelCoeff J i
      = (-1) ^ (k + 1) * ∑ i ∈ Finset.range (J - k), (-1 : ℝ) ^ i * levelCoeff J (k + 1 + i) := by
    rw [show Finset.Ioc k J = Finset.Ico (k + 1) (J + 1) by
        ext i; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range, Finset.mul_sum, show J + 1 - (k + 1) = J - k by omega]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
  obtain ⟨h3, h4⟩ := alternating_sum_mem (J - k) (fun i => levelCoeff J (k + 1 + i))
    (fun i hi => zero_le_one.trans (one_le_levelCoeff (by omega)))
    (fun i _ => levelCoeff_succ_le J (k + 1 + i)) (by omega)
  rw [h2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h3]
  exact h4.trans (levelCoeff_le _ _)

/-- Equation (4.3). -/
theorem norm_nestedFlow_le (g : Cutoff) (J : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : Plane) :
    ‖nestedFlow g J t x‖ ≤
      27 / 8 + 9 / 8 * ∑ i ∈ Finset.Icc 1 J, min 2 (angularSpeed J i * t) := by
  have hpos : ∀ i, 0 ≤ min 2 (angularSpeed J i * t) := fun i =>
    le_min (by norm_num) (mul_nonneg (angularSpeed_nonneg J i) ht)
  rcases exists_smallest_level g J t x with h | ⟨k, hk, hkJ, hx, hlow⟩
  · rw [h, norm_zero]
    have : 0 ≤ ∑ i ∈ Finset.Icc 1 J, min 2 (angularSpeed J i * t) :=
      Finset.sum_nonneg fun i _ => hpos i
    linarith
  have h1 := nestedFlow_of_level g hk hkJ hx hlow
  have h2 := norm_sum_levels_zero_le J k
  have h3 : ‖∑ i ∈ Finset.Ioc k J, levelCoeff J i • perp (unitVec (angle J i t))
      - ∑ i ∈ Finset.Ioc k J, levelCoeff J i • perp (unitVec (angle J i 0))‖
      ≤ 9 / 8 * ∑ i ∈ Finset.Icc 1 J, min 2 (angularSpeed J i * t) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun i => 9 / 8 * min 2 (angularSpeed J i * t))
      fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
        fun i _ _ => mul_nonneg (by norm_num) (hpos i))
    · rw [← smul_sub, ← perp_sub, norm_smul, norm_perp, Real.norm_of_nonneg
        (zero_le_one.trans (one_le_levelCoeff (Finset.mem_Ioc.1 hi).2))]
      refine mul_le_mul (levelCoeff_le J i) ?_ (norm_nonneg _) (by norm_num)
      refine (norm_unitVec_sub_le _ _).trans (le_of_eq ?_)
      rw [angle, angle, mul_zero, add_zero, add_sub_cancel_left,
        abs_of_nonneg (mul_nonneg (angularSpeed_nonneg J i) ht)]
    · rw [Finset.mem_Ioc] at hi; rw [Finset.mem_Icc]; omega
  calc ‖nestedFlow g J t x‖ = ‖(nestedFlow g J t x
        - ∑ i ∈ Finset.Ioc k J, levelCoeff J i • perp (unitVec (angle J i t)))
      + (∑ i ∈ Finset.Ioc k J, levelCoeff J i • perp (unitVec (angle J i t))
        - ∑ i ∈ Finset.Ioc k J, levelCoeff J i • perp (unitVec (angle J i 0)))
      + ∑ i ∈ Finset.Ioc k J, levelCoeff J i • perp (unitVec (angle J i 0))‖ := by congr 1; abel
    _ ≤ 9 / 4 + 9 / 8 * ∑ i ∈ Finset.Icc 1 J, min 2 (angularSpeed J i * t) + 9 / 8 :=
        (norm_add₃_le).trans (add_le_add (add_le_add h1 h3) h2)
    _ = _ := by ring

theorem exists_norm_nestedFlow_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Cutoff) (J : ℕ) (t : ℝ), 0 ≤ t → ∀ x,
      ‖nestedFlow g J t x‖ ≤ C * Real.log (2 + t) := by
  refine ⟨12, by norm_num, fun g J t ht x => (norm_nestedFlow_le g J ht x).trans ?_⟩
  have hlog2 : (0.6931 : ℝ) ≤ Real.log (2 + t) :=
    (by linarith [Real.log_two_gt_d9] : (0.6931 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith))
  -- choose `n` with `9^n ≥ t` and `n ≤ 1 + log (2 + t)`
  set n : ℕ := ⌈Real.log (2 + t)⌉₊ with hn
  have hn1 : (n : ℝ) ≤ Real.log (2 + t) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hn2 : t ≤ 9 ^ n := by
    have h1 : Real.log (2 + t) ≤ n := Nat.le_ceil _
    calc t ≤ 2 + t := by linarith
      _ = Real.exp (Real.log (2 + t)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp n := Real.exp_le_exp.2 h1
      _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 9 ^ n := pow_le_pow_left₀ (Real.exp_pos _).le
          (by linarith [Real.exp_one_lt_d9]) n
  have hsum : ∑ i ∈ Finset.Icc 1 J, min 2 (angularSpeed J i * t) ≤ 2 * n + 1 := by
    have hset : Finset.Icc 1 J ⊆ Finset.Icc 1 n ∪ Finset.Ioc n J := by
      intro i hi; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at hi ⊢; omega
    have hnn : ∀ i, 0 ≤ min 2 (angularSpeed J i * t) := fun i =>
      le_min (by norm_num) (mul_nonneg (angularSpeed_nonneg J i) ht)
    calc _ ≤ ∑ i ∈ Finset.Icc 1 n ∪ Finset.Ioc n J, min 2 (angularSpeed J i * t) :=
          Finset.sum_le_sum_of_subset_of_nonneg hset fun i _ _ => hnn i
      _ ≤ ∑ i ∈ Finset.Icc 1 n, min 2 (angularSpeed J i * t)
          + ∑ i ∈ Finset.Ioc n J, min 2 (angularSpeed J i * t) := by
          rw [← Finset.sum_union_inter]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnn i)
      _ ≤ ∑ _i ∈ Finset.Icc 1 n, (2 : ℝ)
          + ∑ i ∈ Finset.Ioc n J, 9 / 8 * t * ((9 : ℝ) ^ i)⁻¹ := by
          refine add_le_add (Finset.sum_le_sum fun i _ => min_le_left _ _)
            (Finset.sum_le_sum fun i _ => (min_le_right _ _).trans ?_)
          nlinarith [mul_le_mul_of_nonneg_right (angularSpeed_le J i) ht]
      _ ≤ 2 * n + 9 / 8 * t * (1 / 8 * ((9 : ℝ) ^ n)⁻¹) := by
          rw [← Finset.mul_sum]
          refine add_le_add (by simp [mul_comm]) ?_
          exact mul_le_mul_of_nonneg_left (sum_Ioc_inv_pow_le n J) (by positivity)
      _ ≤ 2 * n + 1 := by
          have : t * ((9 : ℝ) ^ n)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).2 hn2
          nlinarith
  linarith

/-! ### The time at which all angles agree -/

lemma angle_alignTime {J i : ℕ} (h : i ≤ J) : ∃ m : ℕ,
    angle J i (alignTime J) = (J + 1 : ℕ) * Real.pi + m * (2 * Real.pi) := by
  have key : ∃ m : ℕ, ∑ k ∈ Finset.Icc i J, ((9 : ℝ) ^ k)⁻¹ * 9 ^ J
      = ((J + 1 - i : ℕ) : ℝ) + 2 * m := by
    induction J, h using Nat.le_induction with
    | base => exact ⟨0, by simp⟩
    | succ n hn ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨4 * (n + 1 - i) + 9 * m, ?_⟩
      rw [Finset.sum_Icc_succ_top (by omega), inv_mul_cancel₀ (by positivity)]
      have : ∑ k ∈ Finset.Icc i n, ((9 : ℝ) ^ k)⁻¹ * 9 ^ (n + 1)
          = 9 * ∑ k ∈ Finset.Icc i n, ((9 : ℝ) ^ k)⁻¹ * 9 ^ n := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
      rw [this, hm, show n + 1 + 1 - i = (n + 1 - i) + 1 by omega]
      push_cast; ring
  obtain ⟨m, hm⟩ := key
  refine ⟨m, ?_⟩
  have h1 : angularSpeed J i * alignTime J
      = (∑ k ∈ Finset.Icc i J, ((9 : ℝ) ^ k)⁻¹ * 9 ^ J) * Real.pi := by
    rw [angularSpeed, alignTime, ← Finset.sum_mul]; ring
  rw [angle, h1, hm, Nat.cast_sub (by omega)]
  push_cast; ring

lemma unitVec_alignTime {J i : ℕ} (h : i ≤ J) :
    unitVec (angle J i (alignTime J)) = unitVec ((J + 1 : ℕ) * Real.pi) := by
  obtain ⟨m, hm⟩ := angle_alignTime h
  rw [hm]
  ext i; fin_cases i <;> simp [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

lemma sub_le_sum_levelCoeff {J k : ℕ} (h : k ≤ J) :
    (J : ℝ) - k ≤ ∑ i ∈ Finset.Ioc k J, levelCoeff J i := by
  calc (J : ℝ) - k = ∑ _i ∈ Finset.Ioc k J, (1 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub h]
    _ ≤ _ := Finset.sum_le_sum fun i hi => one_le_levelCoeff (Finset.mem_Ioc.1 hi).2

lemma norm_sum_levels_alignTime {J k : ℕ} (h : k ≤ J) : (J : ℝ) - k ≤
    ‖∑ i ∈ Finset.Ioc k J, levelCoeff J i • perp (unitVec (angle J i (alignTime J)))‖ := by
  rw [Finset.sum_congr rfl fun i hi => by rw [unitVec_alignTime (Finset.mem_Ioc.1 hi).2],
    ← Finset.sum_smul, norm_smul, norm_perp, norm_unitVec, mul_one]
  exact (sub_le_sum_levelCoeff h).trans (le_abs_self _)

/-- Equation (4.5): the velocity at the point `X_0`, which lies in all cores. -/
lemma nestedFlow_centre_zero (g : Cutoff) (J : ℕ) (t : ℝ) :
    nestedFlow g J t (centre J 0 t)
      = ∑ i ∈ Finset.Ioc 0 J, levelCoeff J i • perp (unitVec (angle J i t)) := by
  have h := sum_core (J := J) (k := 0) t (centre J 0 t)
  rw [sub_self, perp_zero, smul_zero, add_zero] at h
  rw [← h, nestedFlow]
  refine Finset.sum_congr rfl fun j hj => vortex_of_core g ?_
  refine (norm_centre_sub_le (Nat.zero_le j) (Finset.mem_Ioc.1 hj).2 t).trans ?_
  have : (0 : ℝ) < 9 ^ j := by positivity
  linarith

/-- At the time `T_J` all unit vectors agree and the speed at `X_0` is at least `J`. -/
theorem le_norm_nestedFlow_alignTime (g : Cutoff) (J : ℕ) :
    (J : ℝ) ≤ ‖nestedFlow g J (alignTime J) (centre J 0 (alignTime J))‖ := by
  rw [nestedFlow_centre_zero]
  simpa using norm_sum_levels_alignTime (Nat.zero_le J)

theorem le_norm_nestedFlow_near (g : Cutoff) (J : ℕ) {t : ℝ} (ht : |t - alignTime J| ≤ 1) :
    (J : ℝ) / 2 ≤ ‖nestedFlow g J t (centre J 0 t)‖ := by
  rw [nestedFlow_centre_zero]
  set e : Plane := perp (unitVec ((J + 1 : ℕ) * Real.pi)) with he
  have hen : ‖e‖ = 1 := by rw [he, norm_perp, norm_unitVec]
  have hin : ∀ i ∈ Finset.Ioc 0 J, 1 / 2 ≤ ⟪perp (unitVec (angle J i t)), e⟫_ℝ := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    rw [he, ← unitVec_alignTime hi.2, inner_eq]
    have : perp (unitVec (angle J i t)) 0 * perp (unitVec (angle J i (alignTime J))) 0
        + perp (unitVec (angle J i t)) 1 * perp (unitVec (angle J i (alignTime J))) 1
        = Real.cos (angle J i t - angle J i (alignTime J)) := by
      rw [Real.cos_sub]; simp; ring
    rw [this, show angle J i t - angle J i (alignTime J)
      = angularSpeed J i * (t - alignTime J) by unfold angle; ring]
    have h1 : |angularSpeed J i * (t - alignTime J)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (angularSpeed_nonneg J i)]
      have h2 : angularSpeed J i ≤ 1 / 8 := by
        refine (angularSpeed_le J i).trans ?_
        have : ((9 : ℝ) ^ i)⁻¹ ≤ (9 ^ 1)⁻¹ :=
          inv_anti₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) hi.1)
        linarith
      nlinarith [abs_nonneg (t - alignTime J), angularSpeed_nonneg J i]
    have h3 := Real.one_sub_sq_div_two_le_cos (x := angularSpeed J i * (t - alignTime J))
    have h4 : (angularSpeed J i * (t - alignTime J)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    linarith
  calc (J : ℝ) / 2 ≤ ∑ i ∈ Finset.Ioc 0 J, (1 / 2 : ℝ) := by simp; linarith
    _ ≤ ∑ i ∈ Finset.Ioc 0 J, levelCoeff J i * ⟪perp (unitVec (angle J i t)), e⟫_ℝ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := one_le_levelCoeff (Finset.mem_Ioc.1 hi).2
        nlinarith [hin i hi]
    _ = ⟪∑ i ∈ Finset.Ioc 0 J, levelCoeff J i • perp (unitVec (angle J i t)), e⟫_ℝ := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
    _ ≤ _ := (real_inner_le_norm _ _).trans (by rw [hen, mul_one])

/-- Equation (5.3): at the time `T_J` the speed is at least `J - m - 9/4` on the whole disc of
level `m`. -/
theorem le_norm_nestedFlow_disc (g : Cutoff) {J m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ J) {x : Plane}
    (hx : ‖x - centre J m (alignTime J)‖ ≤ 2 * 9 ^ m) :
    (J : ℝ) - m - 9 / 4 ≤ ‖nestedFlow g J (alignTime J) x‖ := by
  classical
  have hex : ∃ k, 1 ≤ k ∧ ‖x - centre J k (alignTime J)‖ ≤ 2 * 9 ^ k := ⟨m, hm, hx⟩
  have hkm : Nat.find hex ≤ m := Nat.find_min' hex ⟨hm, hx⟩
  obtain ⟨hk1, hk2⟩ := Nat.find_spec hex
  have h1 := nestedFlow_of_level g hk1 (hkm.trans hmJ) hk2 fun j hj hjk => by
    by_contra hcon
    exact Nat.find_min hex hjk ⟨hj, not_lt.1 hcon⟩
  have h2 := norm_sum_levels_alignTime (hkm.trans hmJ)
  have h3 : ((Nat.find hex : ℕ) : ℝ) ≤ m := by exact_mod_cast hkm
  have h4 := norm_sub_norm_le (∑ i ∈ Finset.Ioc (Nat.find hex) J,
    levelCoeff J i • perp (unitVec (angle J i (alignTime J)))) (nestedFlow g J (alignTime J) x)
  rw [norm_sub_rev] at h4
  linarith

/-- On the circle of radius `(3/2) ℓ_J` only the largest vortex is present, and its speed is
`3/2`. -/
theorem norm_nestedFlow_circle (g : Cutoff) {J : ℕ} (hJ : 1 ≤ J) (t : ℝ) {x : Plane}
    (hx : ‖x‖ = 3 / 2 * 9 ^ J) : ‖nestedFlow g J t x‖ = 3 / 2 := by
  have h1 : nestedFlow g J t x = vortex g J x := by
    unfold nestedFlow
    rw [Finset.sum_eq_single_of_mem J (by simp [hJ])]
    · simp
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      refine vortex_of_far g ?_
      have h2 := norm_centre_sub_le' (J := J) (j := j) (m := J) hj.2 le_rfl t
      rw [centre_self, sub_zero] at h2
      have h3 : (9 : ℝ) * 9 ^ j ≤ 9 ^ J := by
        calc (9 : ℝ) * 9 ^ j = 9 ^ (j + 1) := by ring
          _ ≤ 9 ^ J := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 := norm_sub_norm_le x (centre J j t)
      have h5 : (0 : ℝ) < 9 ^ J := by positivity
      linarith
  have h2 : (0 : ℝ) < 9 ^ J := by positivity
  rw [h1, vortex_of_core g hx.le, norm_smul, norm_perp, hx, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The vorticity at the common point `X_0(0)` of all cores is `∑ 2 ℓ_j⁻¹ ≥ 2/9`. -/
theorem le_vorticity_nestedFlow (g : Cutoff) {J : ℕ} (hJ : 1 ≤ J) :
    2 / 9 ≤ vorticity (nestedFlow g J 0) (centre J 0 0) := by
  have hev : nestedFlow g J 0 =ᶠ[𝓝 (centre J 0 0)]
      fun x => ∑ j ∈ Finset.Icc 1 J, ((9 : ℝ) ^ j)⁻¹ • perpL (x - centre J j 0) := by
    have : ∀ j ∈ Finset.Icc 1 J, ∀ᶠ x in 𝓝 (centre J 0 0),
        vortex g j (x - centre J j 0) = ((9 : ℝ) ^ j)⁻¹ • perpL (x - centre J j 0) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have h1 : ‖centre J 0 0 - centre J j 0‖ < 3 / 2 * 9 ^ j := by
        refine (norm_centre_sub_le (Nat.zero_le j) hj.2 0).trans_lt ?_
        have : (0 : ℝ) < 9 ^ j := by positivity
        linarith
      have hc : Continuous fun x : Plane => ‖x - centre J j 0‖ := by fun_prop
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h1] with x hx
      exact vortex_of_core g (le_of_lt hx)
    filter_upwards [(Finset.eventually_all _).2 this] with x hx
    exact Finset.sum_congr rfl hx
  have hd : HasFDerivAt (fun x => ∑ j ∈ Finset.Icc 1 J, ((9 : ℝ) ^ j)⁻¹ • perpL (x - centre J j 0))
      (∑ j ∈ Finset.Icc 1 J, ((9 : ℝ) ^ j)⁻¹ • perpL) (centre J 0 0) := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have h1 : HasFDerivAt (fun x : Plane => perpL (x - centre J j 0)) perpL (centre J 0 0) := by
      have h := perpL.hasFDerivAt.comp (centre J 0 0)
        ((hasFDerivAt_id (𝕜 := ℝ) (centre J 0 0)).sub_const (centre J j 0))
      simpa [Function.comp_def] using h
    exact h1.const_smul (((9 : ℝ) ^ j)⁻¹)
  have hv : ∀ v, fderiv ℝ (nestedFlow g J 0) (centre J 0 0) v
      = (∑ j ∈ Finset.Icc 1 J, ((9 : ℝ) ^ j)⁻¹) • perp v := by
    intro v
    rw [hev.fderiv_eq, hd.fderiv, ← Finset.sum_smul]; rfl
  unfold vorticity
  rw [hv, hv]
  have h9 : ((9 : ℝ) ^ 1)⁻¹ ≤ ∑ j ∈ Finset.Icc 1 J, ((9 : ℝ) ^ j)⁻¹ :=
    Finset.single_le_sum (f := fun j => ((9 : ℝ) ^ j)⁻¹) (fun j _ => by positivity)
      (Finset.mem_Icc.2 ⟨le_rfl, hJ⟩)
  simp
  linarith

end NestedVortices
