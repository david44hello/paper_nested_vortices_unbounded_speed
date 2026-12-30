-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Viscous
public import NestedVortices.MildLocal

/-!
# Theorem 1.1 for positive viscosity
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### The time intervals and the choice of viscosity -/

private lemma viscousMain_alignTime_pos (J : ℕ) : 0 < alignTime J := by
  unfold alignTime
  positivity

/-- A geometric subdivision of the time axis. We use one copy of a nested flow for
each interval `[k,k+1]`. Before the first geometric threshold we use the outer circle
of a nested flow, where the Euler speed is `3/2` at every time. -/
private lemma viscousMain_window {A : ℝ} (hA : 1 ≤ A) (k : ℕ) :
    ∃ (n : ℕ) (s : ℝ), A * 729 ^ n ≤ s ∧ (k : ℝ) ≤ s ∧
      s < A * 729 ^ (n + 1) ∧ (n = 0 ∨ s = (k : ℝ)) := by
  classical
  let s : ℝ := max A (k : ℝ)
  have hsA : A ≤ s := le_max_left _ _
  have hsk : (k : ℝ) ≤ s := le_max_right _ _
  have hu : ∀ j : ℕ, (j : ℝ) ≤ A * 729 ^ j := by
    intro j
    induction j with
    | zero =>
      rw [Nat.cast_zero, pow_zero, mul_one]
      linarith
    | succ j ih =>
      have hp : 1 ≤ (729 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have h1 : A ≤ A * 729 ^ j :=
        le_mul_of_one_le_right (by linarith) hp
      rw [Nat.cast_succ, pow_succ, ← mul_assoc]
      linarith
  have hex : ∃ j : ℕ, s < A * 729 ^ (j + 1) := by
    obtain ⟨j, hj⟩ := exists_nat_gt s
    refine ⟨j, lt_of_lt_of_le ?_ (hu (j + 1))⟩
    rw [Nat.cast_succ]
    linarith
  refine ⟨Nat.find hex, s, ?_, hsk, Nat.find_spec hex, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, pow_zero, mul_one]
      exact hsA
    · have hmin : ¬s < A * 729 ^ (Nat.find hex - 1 + 1) :=
        Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
      exact not_lt.1 hmin
  · rcases le_total A (k : ℝ) with h | h
    · exact Or.inr (max_eq_right h)
    · left
      have hfirst : s < A * 729 ^ (0 + 1 : ℕ) := by
        rw [show s = A from max_eq_left h, pow_one]
        linarith
      have hzero : Nat.find hex ≤ 0 := Nat.find_min' hex hfirst
      exact le_antisymm hzero (Nat.zero_le _)

/-- A logarithmic lower bound follows from a lower bound linear in the index of
the geometric subdivision. -/
private lemma viscousMain_log {A : ℝ} (hA : 1 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      t ≤ A * 729 ^ (n + 1) + 1 →
      c * Real.log (2 + t) ≤ ((n : ℝ) + 1) / 4 := by
  let B : ℝ := Real.log (A + 3) + Real.log 729
  have h1 : 0 ≤ Real.log (A + 3) := Real.log_nonneg (by linarith)
  have h2 : 0 < Real.log 729 := Real.log_pos (by norm_num)
  have hB : 0 < B := add_pos_of_nonneg_of_pos h1 h2
  refine ⟨1 / (4 * B), by positivity, fun n t ht ht' => ?_⟩
  have hp : 1 ≤ (729 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
  have harg : 2 + t ≤ (A + 3) * 729 ^ (n + 1) := by
    linarith only [ht', hp]
  have hlog := Real.log_le_log (by linarith : 0 < 2 + t) harg
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, Nat.cast_succ] at hlog
  have hn : 0 ≤ (n : ℝ) * Real.log (A + 3) :=
    mul_nonneg (by positivity) h1
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  dsimp only [B]
  linarith only [hlog, hn]

/-- The viscosity chosen to bring the alignment time to `s`. -/
private lemma viscousMain_scale {N n : ℕ} {δ A s : ℝ} (hδ : 0 < δ)
    (hA : alignTime N ≤ A) (hA' : alignTime N ^ 3 / δ ≤ A)
    (hs : A * 729 ^ n ≤ s) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ b ≤ δ / alignTime (N + n) ^ 2 ∧
      b * s = alignTime (N + n) := by
  have hT := viscousMain_alignTime_pos N
  have hT' := viscousMain_alignTime_pos (N + n)
  have hA0 : 0 < A := hT.trans_le hA
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have he : alignTime (N + n) = alignTime N * 9 ^ n := by
    unfold alignTime
    rw [pow_add, mul_assoc]
  have h9 : ((9 : ℝ) ^ n) ^ 3 = 729 ^ n := by
    rw [← pow_mul, Nat.mul_comm n 3, pow_mul]
    norm_num
  have he3 : alignTime (N + n) ^ 3 = alignTime N ^ 3 * 729 ^ n := by
    rw [he, mul_pow, h9]
  have hsmall : alignTime (N + n) ≤ s := by
    rw [he]
    refine le_trans ?_ hs
    exact mul_le_mul hA (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
      (by positivity) hA0.le
  have hcub : alignTime (N + n) ^ 3 / δ ≤ s := by
    calc
      alignTime (N + n) ^ 3 / δ = alignTime N ^ 3 / δ * 729 ^ n := by
        rw [he3]
        ring
      _ ≤ A * 729 ^ n := mul_le_mul_of_nonneg_right hA' (by positivity)
      _ ≤ s := hs
  refine ⟨alignTime (N + n) / s, div_pos hT' hs0, (div_le_one hs0).2 hsmall,
    ?_, div_mul_cancel₀ _ hs0.ne'⟩
  rw [div_le_div_iff₀ hs0 (by positivity)]
  have h := (div_le_iff₀ hδ).1 hcub
  linarith only [h]

/-! ### Large values of the individual solutions -/

private lemma viscousMain_circle (g : Cutoff) {J : ℕ} (hJ : 1 ≤ J) (t : ℝ) :
    ∃ x : Plane, ‖x‖ ≤ 2 * 9 ^ J ∧ ‖nestedFlow g J t x‖ = 3 / 2 := by
  let x : Plane := (3 / 2 * (9 : ℝ) ^ J) • basisVec 0
  have hx : ‖x‖ = 3 / 2 * 9 ^ J := by
    dsimp only [x]
    rw [norm_smul, norm_basisVec, mul_one, Real.norm_of_nonneg (by positivity)]
  refine ⟨x, ?_, norm_nestedFlow_circle g hJ t hx⟩
  rw [hx]
  linarith [show (0 : ℝ) < 9 ^ J by positivity]

/-- For the first interval of scales we can use the outer circle throughout the
time interval of the approximation. For all subsequent scales we use the
velocity at the common centre of the cores. -/
private lemma viscousMain_euler_point (g : Cutoff) {N n : ℕ} (hN : 4 ≤ N)
    {τ L : ℝ} (hL : L ≤ ((n : ℝ) + 1) / 4)
    (ht : n = 0 ∨ |τ - alignTime (N + n)| ≤ 1) :
    ∃ y : Plane, ‖y‖ ≤ 2 * 9 ^ (N + n) ∧
      L + 5 / 4 ≤ ‖nestedFlow g (N + n) τ y‖ := by
  rcases ht with h | h
  · subst n
    obtain ⟨y, hy, hy'⟩ := viscousMain_circle g (J := N + 0) (by omega) τ
    refine ⟨y, hy, ?_⟩
    rw [hy']
    rw [Nat.cast_zero] at hL
    linarith
  · refine ⟨centre (N + n) 0 τ, ?_, ?_⟩
    · have hc := norm_centre_sub_le (J := N + n) (Nat.zero_le (N + n)) le_rfl τ
      rw [centre_self, sub_zero] at hc
      linarith [show (0 : ℝ) < 9 ^ (N + n) by positivity]
    · have hlow := le_norm_nestedFlow_near g (N + n) h
      have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
      have hn : (0 : ℝ) ≤ n := by positivity
      rw [Nat.cast_add] at hlow
      linarith

/-- For each unit time interval choose a number of levels and a small viscosity.
The additive margin pays for the viscous approximation and the local comparison. -/
private lemma viscousMain_parameters (g : Cutoff) {N : ℕ} (hN : 4 ≤ N)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ (J : ℕ) (b : ℝ),
      N ≤ J ∧ 0 < b ∧ b ≤ 1 ∧ b ≤ δ / alignTime J ^ 2 ∧
      ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        b * t ∈ Icc 0 (alignTime J + 1) ∧
        ∃ y : Plane, ‖y‖ ≤ 2 * 9 ^ J ∧
          c * Real.log (2 + t) + 5 / 4 ≤ ‖nestedFlow g J (b * t) y‖ := by
  let A : ℝ := max 1 (max (alignTime N) (alignTime N ^ 3 / δ))
  have hA : 1 ≤ A := le_max_left _ _
  have hAT : alignTime N ≤ A :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hAδ : alignTime N ^ 3 / δ ≤ A :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨c, hc, hlog⟩ := viscousMain_log hA
  refine ⟨c, hc, fun k => ?_⟩
  obtain ⟨n, s, hs, hks, hs', hcase⟩ := viscousMain_window hA k
  obtain ⟨b, hb, hb1, hbδ, hbs⟩ := viscousMain_scale hδ hAT hAδ hs
  refine ⟨N + n, b, by omega, hb, hb1, hbδ, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1
  have ht1 : t ≤ s + 1 := by linarith only [ht.2, hks]
  have ht2 : t ≤ A * 729 ^ (n + 1) + 1 := by linarith only [ht1, hs']
  have hbt : b * t ≤ alignTime (N + n) + 1 := by
    calc
      b * t ≤ b * (s + 1) := mul_le_mul_of_nonneg_left ht1 hb.le
      _ = alignTime (N + n) + b := by rw [mul_add, hbs, mul_one]
      _ ≤ alignTime (N + n) + 1 := by linarith
  refine ⟨⟨mul_nonneg hb.le ht0, hbt⟩,
    viscousMain_euler_point g hN (hlog n t ht0 ht2) ?_⟩
  rcases hcase with h | h
  · exact Or.inl h
  · right
    have hst : s ≤ t := h.le.trans ht.1
    have hlow := mul_le_mul_of_nonneg_left hst hb.le
    rw [hbs] at hlow
    exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma viscousMain_inv_point {b R : ℝ} (hb : 0 < b) {y : Plane}
    (hy : ‖y‖ ≤ R) : ‖b⁻¹ • y‖ ≤ R / b := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hb).le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hy (inv_pos.2 hb).le

/-- The collection of solutions with viscosity one. Each has a large value
inside its specified disc at every time of its assigned unit interval. -/
private lemma viscousMain_blocks (g : Cutoff) (hG : GlobalMildSolutions)
    (hS : SmoothMildSolutions) (hP : VorticityMaximumPrinciple) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      ∃ (J : ℕ) (b : ℝ) (v : ℝ → Plane → Plane),
        1 ≤ J ∧ 0 < b ∧ b ≤ 1 ∧
        IsMildSolution 1 (fun x => nestedFlow g J 0 (b • x)) v ∧
        ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
          ∃ x : Plane, ‖x‖ ≤ 2 * 9 ^ J / b ∧
            c * Real.log (2 + t) + 1 ≤ ‖v t x‖ := by
  obtain ⟨δ, hδ, ε, hε, hclose⟩ := viscous_closeness g hG hS hP
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hclose.and (hε.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4))).and
      (eventually_ge_atTop (4 : ℕ)))
  have hN4 : 4 ≤ N := (hN N le_rfl).2
  obtain ⟨c, hc, hparam⟩ := viscousMain_parameters g hN4 hδ
  refine ⟨c, hc, fun k => ?_⟩
  obtain ⟨J, b, hJ, hb, hb1, hbδ, htime⟩ := hparam k
  obtain ⟨⟨happrox, herr⟩, hJ4⟩ := hN J hJ
  obtain ⟨u, hu, -⟩ := hG b hb (nestedFlow g J 0) (nestedFlow_isBUC g J 0)
  have hv : IsMildSolution 1 (fun x => nestedFlow g J 0 (b • x))
      (fun t x => u (b * t) (b • x)) := by
    have h := IsMildSolution.rescale hb (show (0 : ℝ) < 1 from one_pos) hb hu
    simpa only [mul_one, div_self hb.ne', one_mul, one_smul] using h
  refine ⟨J, b, fun t x => u (b * t) (b • x), by omega, hb, hb1, hv,
    fun t ht => ?_⟩
  obtain ⟨hbt, y, hy, hy'⟩ := htime t ht
  have he := happrox b hb hbδ u hu (b * t) hbt y
  refine ⟨b⁻¹ • y, viscousMain_inv_point hb hy, ?_⟩
  change c * Real.log (2 + t) + 1 ≤ ‖u (b * t) (b • (b⁻¹ • y))‖
  rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  have hnorm := norm_sub_norm_le (nestedFlow g J (b * t) y) (u (b * t) y)
  rw [norm_sub_rev] at hnorm
  linarith only [hy', he, herr, hnorm]

/-! ### Smoothness, derivative bounds and the data space -/

private lemma viscousMain_initial_bound (g : Cutoff) (J : ℕ) (x : Plane) :
    ‖nestedFlow g J 0 x‖ ≤ 4 := by
  have h := norm_nestedFlow_le g J (t := 0) le_rfl x
  have hs : ∑ i ∈ Finset.Icc 1 J, min 2 (angularSpeed J i * 0) = (0 : ℝ) := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_zero, min_eq_right (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs, mul_zero, add_zero] at h
  linarith

/-- The common derivative bounds survive all the spatial contractions used
to change the viscosity to one. -/
private lemma viscousMain_derivatives (g : Cutoff) (m : ℕ) :
    ∃ C : ℝ, ∀ (J : ℕ) (b : ℝ), 0 < b → b ≤ 1 → ∀ x : Plane,
      ‖iteratedFDeriv ℝ m (fun y => nestedFlow g J 0 (b • y)) x‖ ≤ C := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    refine ⟨4, fun J b _ _ x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact viscousMain_initial_bound g J (b • x)
  · obtain ⟨C, -, hC⟩ := exists_iteratedFDeriv_nestedFlow_le g (m := m) (by omega)
    refine ⟨C, fun J b hb hb1 x => ?_⟩
    have hd : ContDiff ℝ m (nestedFlow g J 0) :=
      (contDiff_nestedFlow g J 0).of_le (by exact_mod_cast le_top)
    rw [iteratedFDeriv_comp_const_smul _ hd, norm_smul,
      Real.norm_of_nonneg (pow_pos hb m).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb.le hb1)).trans
      (hC J 0 (b • x))

private lemma viscousMain_div_scale {f : Plane → Plane} (hf : ContDiff ℝ ∞ f)
    (hdiv : ∀ x, divergence f x = 0) (a b : ℝ) (x : Plane) :
    divergence (fun y => a • f (b • y)) x = 0 := by
  have hc : ContDiff ℝ ∞ (fun y : Plane => f (b • y)) :=
    hf.comp (contDiff_const_smul b)
  have h1 : fderiv ℝ (fun y : Plane => f (b • y)) x = b • fderiv ℝ f (b • x) :=
    fderiv_comp_smul b
  have h2 : HasFDerivAt (fun y : Plane => a • f (b • y))
      (a • fderiv ℝ (fun y : Plane => f (b • y)) x) x :=
    ((hc.differentiable (by simp)) x).hasFDerivAt.const_smul a
  have h0 := hdiv (b • x)
  unfold divergence at h0 ⊢
  rw [h2.fderiv, h1]
  change a * (b * fderiv ℝ f (b • x) (basisVec 0) 0)
    + a * (b * fderiv ℝ f (b • x) (basisVec 1) 1) = 0
  linear_combination (a * b) * h0

private lemma viscousMain_smooth_scale {f : Plane → Plane}
    (hf : SmoothWithBoundedDerivatives f) (a b : ℝ) :
    SmoothWithBoundedDerivatives (fun y => a • f (b • y)) := by
  have hc : ContDiff ℝ ∞ (fun y : Plane => f (b • y)) :=
    hf.1.comp (contDiff_const_smul b)
  refine ⟨hc.const_smul a, fun m => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 m
  have h1 : ContDiff ℝ m f := hf.1.of_le (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ m (fun y : Plane => f (b • y)) :=
    hc.of_le (by exact_mod_cast le_top)
  refine ⟨‖a‖ * (‖b ^ m‖ * C), fun x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' h2.contDiffAt,
    iteratedFDeriv_comp_const_smul _ h1, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hC (b • x)) (norm_nonneg _)) (norm_nonneg _)

private lemma viscousMain_uniformContinuous {f : Plane → Plane}
    (hf : SmoothWithBoundedDerivatives f) : UniformContinuous f := by
  obtain ⟨C, hC⟩ := hf.2 1
  have hD : ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
    intro x
    simpa only [norm_iteratedFDeriv_one] using hC x
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hD 0)
  let K : NNReal := ⟨C, hC0⟩
  have hL : LipschitzWith K f := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hf.1.differentiable (by simp)) ?_
    intro x
    change ‖fderiv ℝ f x‖ ≤ C
    exact hD x
  exact hL.uniformContinuous

private lemma viscousMain_buc {f : Plane → Plane}
    (hf : SmoothWithBoundedDerivatives f) (hdiv : ∀ x, divergence f x = 0)
    (hb : ∀ x, ‖f x‖ ≤ 4) : IsBUCDivergenceFree f :=
  ⟨viscousMain_uniformContinuous hf, ⟨4, hb⟩,
    weaklyDivergenceFree_of_smooth hf.1 hdiv⟩

/-! ### Choice of the comparison radii -/

/-- A sufficiently large disc of agreement gives an error at most one inside
the prescribed smaller disc, uniformly under translation. -/
private lemma viscousMain_radius (hB : LinearVelocityBound) {T R : ℝ}
    (hT : 0 < T) (hR : 0 ≤ R) :
    ∃ r : ℝ, R ≤ r ∧
      ∀ (f w : Plane → Plane) (u v : ℝ → Plane → Plane) (a : Plane),
        (∀ x, ‖f x‖ ≤ 4) → (∀ x, ‖w x‖ ≤ 4) →
        (∀ x, ‖x - a‖ ≤ r → f x = w (x - a)) →
        IsMildSolution 1 f u → IsMildSolution 1 w v →
        ∀ t ∈ Icc 0 T, ∀ x, ‖x‖ ≤ R →
          ‖u t (x + a) - v t x‖ ≤ 1 := by
  obtain ⟨C, hC, hcomp⟩ := mild_local_comparison hB hT
  let D : ℝ := C * Real.sqrt (1 + R)
  let r : ℝ := R + D ^ 2
  have hD : 0 ≤ D := mul_nonneg hC (Real.sqrt_nonneg _)
  have hr : R ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  have hr0 : 0 ≤ r := hR.trans hr
  have hsmall : C * Real.sqrt (1 + R) / Real.sqrt (1 + r) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 (by linarith))]
    change D ≤ Real.sqrt (1 + r)
    calc
      D = Real.sqrt (D ^ 2) := (Real.sqrt_sq hD).symm
      _ ≤ Real.sqrt (1 + r) := Real.sqrt_le_sqrt (by
        dsimp only [r]
        linarith)
  refine ⟨r, hr, fun f w u v a hf hw he hu hv t ht x hx => ?_⟩
  have hv' := hv.translate a
  have hf' : IsBUCDivergenceFree f := by
    rw [← hu.initial]
    exact hu.mem_space 0 le_rfl
  have hw' : IsBUCDivergenceFree (fun y => w (y - a)) := by
    rw [← hv'.initial]
    exact hv'.mem_space 0 le_rfl
  have hx' : ‖x + a - a‖ ≤ R := by
    rw [add_sub_cancel_right]
    exact hx
  have h := hcomp f (fun y => w (y - a)) u (fun s y => v s (y - a)) a r hr0
    hf' hw' hf (fun y => hw (y - a)) he hu hv' R hR t ht (x + a) hx'
  change ‖u t (x + a) - v t (x + a - a)‖ ≤
    C * Real.sqrt (1 + R) / Real.sqrt (1 + r) at h
  rw [add_sub_cancel_right] at h
  exact h.trans hsmall

/-! ### Superposition of the initial data -/

/-- Centres on a ray. The extra separation makes the sum locally equal to
one of its translated summands, even at the boundary of a support. -/
private lemma viscousMain_centres {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) :
    ∃ a : ℕ → Plane, (∀ k : ℕ, (k : ℝ) + r k ≤ ‖a k‖) ∧
      ∀ i j : ℕ, i ≠ j → r i + r j + 2 < ‖a i - a j‖ := by
  let d : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, (2 * r i + 3)
  let a : ℕ → Plane := fun k => (d k + r k) • basisVec 0
  have hsucc : ∀ k, d (k + 1) = d k + (2 * r k + 3) := by
    intro k
    dsimp only [d]
    rw [Finset.sum_range_succ]
  have hmono : Monotone d := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [hsucc]
    linarith [hr k]
  have hd : ∀ k : ℕ, (k : ℝ) ≤ d k := by
    intro k
    induction k with
    | zero => simp [d]
    | succ k ih =>
      rw [Nat.cast_succ, hsucc]
      linarith [hr k]
  have ha : ∀ k, ‖a k‖ = d k + r k := by
    intro k
    have hd0 : 0 ≤ d k := (Nat.cast_nonneg k).trans (hd k)
    dsimp only [a]
    rw [norm_smul, norm_basisVec, mul_one, Real.norm_of_nonneg (add_nonneg hd0 (hr k))]
  have hlt : ∀ i j : ℕ, i < j → r i + r j + 2 < ‖a i - a j‖ := by
    intro i j hij
    have h1 := hmono (show i + 1 ≤ j from hij)
    rw [hsucc] at h1
    have h2 := norm_sub_norm_le (a j) (a i)
    rw [ha, ha, norm_sub_rev] at h2
    linarith
  refine ⟨a, fun k => ?_, fun i j hij => ?_⟩
  · rw [ha]
    linarith [hd k]
  · rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · rw [norm_sub_rev, add_comm (r i) (r j)]
      exact hlt j i h

/-- A sum of separated smooth fields with common derivative bounds.

The hypothesis about a point of speed `3/2` in every copy gives points of
that speed arbitrarily far from the origin. -/
private lemma viscousMain_superposition {r : ℕ → ℝ} {w : ℕ → Plane → Plane}
    (hr : ∀ k, 0 ≤ r k)
    (hc : ∀ k, ContDiff ℝ ∞ (w k))
    (hdiv : ∀ k x, divergence (w k) x = 0)
    (hb : ∀ k x, ‖w k x‖ ≤ 4)
    (hs : ∀ k x, r k < ‖x‖ → w k x = 0)
    (hd : ∀ m : ℕ, ∃ C : ℝ, ∀ k x, ‖iteratedFDeriv ℝ m (w k) x‖ ≤ C)
    (hp : ∀ k, ∃ x : Plane, ‖x‖ ≤ r k ∧ ‖w k x‖ = 3 / 2) :
    ∃ (a : ℕ → Plane) (f : Plane → Plane),
      SmoothWithBoundedDerivatives f ∧
      (∀ x, divergence f x = 0) ∧
      (∀ x, ‖f x‖ ≤ 4) ∧
      (∀ k x, ‖x - a k‖ ≤ r k → f x = w k (x - a k)) ∧
      (∀ R : ℝ, ∃ x : Plane, R ≤ ‖x‖ ∧ ‖f x‖ = 3 / 2) := by
  classical
  obtain ⟨a, ha, hsep⟩ := viscousMain_centres hr
  let f : Plane → Plane := fun x => ∑' k, w k (x - a k)
  have htri : ∀ x y z : Plane, ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    intro x y z
    simpa only [dist_eq_norm] using dist_triangle x y z
  -- In this enlarged disc every other summand vanishes.
  have hnear : ∀ k x, ‖x - a k‖ ≤ r k + 2 → f x = w k (x - a k) := by
    intro k x hx
    change (∑' j, w j (x - a j)) = w k (x - a k)
    refine tsum_eq_single k fun j hj => hs j _ ?_
    have h1 := htri (a k) x (a j)
    rw [norm_sub_rev (a k) x] at h1
    have h2 := hsep k j (Ne.symm hj)
    linarith
  have hagree : ∀ k x, ‖x - a k‖ ≤ r k → f x = w k (x - a k) := by
    intro k x hx
    exact hnear k x (by linarith)
  -- At every point the sum agrees on a neighbourhood with a single summand.
  have hloc : ∀ x : Plane, ∃ k : ℕ,
      f =ᶠ[𝓝 x] fun y => w k (y - a k) := by
    intro x
    by_cases h : ∃ k, ‖x - a k‖ ≤ r k + 1
    · obtain ⟨k, hk⟩ := h
      refine ⟨k, ?_⟩
      filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact hnear k y (by linarith [htri y x (a k)])
    · push Not at h
      refine ⟨0, ?_⟩
      filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
      have hz : ∀ j, w j (y - a j) = 0 := by
        intro j
        apply hs
        linarith [h j, htri x y (a j)]
      simp only [f, hz, tsum_zero]
  have hsm : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨k, hk⟩ := hloc x
    have hck : ContDiff ℝ ∞ (fun y => w k (y - a k)) :=
      (hc k).comp (contDiff_id.sub contDiff_const)
    exact hck.contDiffAt.congr_of_eventuallyEq hk
  refine ⟨a, f, ⟨hsm, ?_⟩, ?_, ?_, hagree, ?_⟩
  · intro m
    obtain ⟨C, hC⟩ := hd m
    refine ⟨C, fun x => ?_⟩
    obtain ⟨k, hk⟩ := hloc x
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hk m).self_of_nhds, iteratedFDeriv_comp_sub]
    exact hC k (x - a k)
  · intro x
    obtain ⟨k, hk⟩ := hloc x
    have ht : HasFDerivAt (fun y => w k (y - a k))
        (fderiv ℝ (w k) (x - a k)) x := by
      have h1 := (((hc k).differentiable (by simp)) (x - a k)).hasFDerivAt
      have h2 := h1.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (a k))
      simpa [Function.comp_def] using h2
    rw [divergence_congr hk]
    unfold divergence
    rw [ht.fderiv]
    exact hdiv k (x - a k)
  · intro x
    obtain ⟨k, hk⟩ := hloc x
    rw [hk.eq_of_nhds]
    exact hb k (x - a k)
  · intro R
    obtain ⟨k, hk⟩ := exists_nat_ge R
    obtain ⟨x, hx, hx'⟩ := hp k
    have he := hagree k (x + a k) (by
      rw [add_sub_cancel_right]
      exact hx)
    rw [add_sub_cancel_right] at he
    refine ⟨x + a k, ?_, ?_⟩
    · have h1 := norm_sub_norm_le (a k) (x + a k)
      rw [show a k - (x + a k) = -x by abel, norm_neg] at h1
      linarith [ha k]
    · rw [he, hx']

/-! ### Infinite energy -/

/-- A uniformly continuous field with speed bounded below at points arbitrarily
far from the origin has infinite energy.

Indeed the translates of a fixed disc about those points have a common positive
lower bound for the integral of the squared speed. If the energy were finite,
dominated convergence would force these lower bounds to tend to zero. -/
private lemma viscousMain_infinite_energy {f : Plane → Plane}
    (hf : UniformContinuous f) {d : ℝ} (hd : 0 < d)
    (hfar : ∀ R : ℝ, ∃ x : Plane, R ≤ ‖x‖ ∧ d ≤ ‖f x‖) :
    ¬ MemLp f 2 volume := by
  classical
  intro hm
  have hi : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    hm.integrable_norm_pow two_ne_zero
  obtain ⟨r, hr, hcont⟩ := Metric.uniformContinuous_iff.1 hf (d / 2) (by positivity)
  have hex : ∀ n : ℕ, ∃ x : Plane, (n : ℝ) ≤ ‖x‖ ∧ d ≤ ‖f x‖ :=
    fun n => hfar (n : ℝ)
  choose p hp hp' using hex
  let χ : Plane → ℝ :=
    (Metric.ball (0 : Plane) r).indicator (fun _ => (d / 2) ^ 2)
  have hχ : Measurable χ :=
    measurable_const.indicator measurableSet_ball
  have hpos : 0 < ∫ x, χ x := by
    have hmB : 0 < volume.real (Metric.ball (0 : Plane) r) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne'
        measure_ball_lt_top.ne
    dsimp only [χ]
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
    exact mul_pos hmB (by positivity)
  have hbound : ∀ (n : ℕ) (x : Plane), ‖χ (x - p n)‖ ≤ ‖f x‖ ^ 2 := by
    intro n x
    dsimp only [χ]
    by_cases hx : x - p n ∈ Metric.ball (0 : Plane) r
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
      have hdist : dist (p n) x < r := by
        rw [dist_comm, dist_eq_norm]
        simpa only [Metric.mem_ball, dist_zero_right] using hx
      have hclose : dist (f (p n)) (f x) < d / 2 := hcont hdist
      rw [dist_eq_norm] at hclose
      have hl : d / 2 ≤ ‖f x‖ := by
        linarith [hp' n, norm_sub_norm_le (f (p n)) (f x)]
      exact pow_le_pow_left₀ (by positivity) hl 2
    · rw [indicator_of_notMem hx, norm_zero]
      exact sq_nonneg _
  have hpoint : ∀ x : Plane, Tendsto (fun n => χ (x - p n)) atTop (𝓝 0) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ + r)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hx : x - p n ∉ Metric.ball (0 : Plane) r := by
      rw [Metric.mem_ball, dist_zero_right, not_lt, norm_sub_rev]
      linarith [hp n, norm_sub_norm_le (p n) x]
    dsimp only [χ]
    rw [indicator_of_notMem hx]
  have hlim : Tendsto (fun n => ∫ x, χ (x - p n)) atTop
      (𝓝 (∫ _x : Plane, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2)
      ?_ hi ?_ ?_
    · intro n
      have ht : Continuous (fun x : Plane => x - p n) := by fun_prop
      exact (hχ.comp ht.measurable).aestronglyMeasurable
    · intro n
      exact ae_of_all _ (hbound n)
    · exact ae_of_all _ hpoint
  have hconst : Tendsto (fun n => ∫ x, χ (x - p n)) atTop
      (𝓝 (∫ x, χ x)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (integral_sub_right_eq_self (μ := (volume : Measure Plane)) χ (p n)).symm
  have he := tendsto_nhds_unique hconst hlim
  rw [integral_zero] at he
  exact hpos.ne' he

/-! ### Assembly at viscosity one -/

/-- The initial fields of the rescaled nested flows meet the hypotheses of the
superposition lemma for every choice of larger comparison radii. -/
private lemma viscousMain_assemble (g : Cutoff) {J : ℕ → ℕ} {b r : ℕ → ℝ}
    (hJ : ∀ k, 1 ≤ J k) (hb : ∀ k, 0 < b k) (hb1 : ∀ k, b k ≤ 1)
    (hr : ∀ k, 2 * 9 ^ J k / b k ≤ r k) :
    ∃ (a : ℕ → Plane) (f : Plane → Plane),
      SmoothWithBoundedDerivatives f ∧
      (∀ x, divergence f x = 0) ∧
      (∀ x, ‖f x‖ ≤ 4) ∧
      (∀ k x, ‖x - a k‖ ≤ r k →
        f x = nestedFlow g (J k) 0 (b k • (x - a k))) ∧
      (∀ R : ℝ, ∃ x : Plane, R ≤ ‖x‖ ∧ ‖f x‖ = 3 / 2) := by
  let w : ℕ → Plane → Plane := fun k x => nestedFlow g (J k) 0 (b k • x)
  have hr0 : ∀ k, 0 ≤ r k := by
    intro k
    have hb0 := hb k
    exact le_trans (by positivity) (hr k)
  have hc : ∀ k, ContDiff ℝ ∞ (w k) := fun k =>
    (contDiff_nestedFlow g (J k) 0).comp (contDiff_const_smul (b k))
  have hdiv : ∀ k x, divergence (w k) x = 0 := by
    intro k x
    obtain ⟨p, q, he⟩ := nestedFlow_compactEuler g (hJ k)
    have h := viscousMain_div_scale (contDiff_nestedFlow g (J k) 0)
      (he.solution.divergence_free 0) 1 (b k) x
    simpa only [one_smul] using h
  have hbound : ∀ k x, ‖w k x‖ ≤ 4 :=
    fun k x => viscousMain_initial_bound g (J k) (b k • x)
  have hs : ∀ k x, r k < ‖x‖ → w k x = 0 := by
    intro k x hx
    obtain ⟨p, q, he⟩ := nestedFlow_compactEuler g (hJ k)
    refine (he.support 0 (b k • x) ?_).1
    rw [norm_smul, Real.norm_of_nonneg (hb k).le]
    have h1 := (div_lt_iff₀ (hb k)).1 ((hr k).trans_lt hx)
    linarith
  have hd : ∀ m : ℕ, ∃ C : ℝ, ∀ k x, ‖iteratedFDeriv ℝ m (w k) x‖ ≤ C := by
    intro m
    obtain ⟨C, hC⟩ := viscousMain_derivatives g m
    exact ⟨C, fun k x => hC (J k) (b k) (hb k) (hb1 k) x⟩
  have hp : ∀ k, ∃ x : Plane, ‖x‖ ≤ r k ∧ ‖w k x‖ = 3 / 2 := by
    intro k
    obtain ⟨y, hy, hy'⟩ := viscousMain_circle g (hJ k) 0
    refine ⟨(b k)⁻¹ • y, (viscousMain_inv_point (hb k) hy).trans (hr k), ?_⟩
    change ‖nestedFlow g (J k) 0 (b k • ((b k)⁻¹ • y))‖ = 3 / 2
    rw [smul_smul, mul_inv_cancel₀ (hb k).ne', one_smul]
    exact hy'
  exact viscousMain_superposition hr0 hc hdiv hbound hs hd hp

/-- At viscosity one we keep the pointwise form of both lower bounds, so that
they can subsequently be rescaled without a change of variables in an `L^p`
norm. -/
private lemma viscousMain_unit (hG : GlobalMildSolutions) (hB : LinearVelocityBound)
    (hS : SmoothMildSolutions) (hP : VorticityMaximumPrinciple) :
    ∃ c : ℝ, 0 < c ∧ ∃ f : Plane → Plane,
      SmoothWithBoundedDerivatives f ∧
      (∀ x, divergence f x = 0) ∧
      (∀ R : ℝ, ∃ x : Plane, R ≤ ‖x‖ ∧ ‖f x‖ = 3 / 2) ∧
      ∃ u : ℝ → Plane → Plane, IsMildSolution 1 f u ∧
        ∀ t, 0 ≤ t → ∃ x : Plane, c * Real.log (2 + t) ≤ ‖u t x‖ := by
  classical
  obtain ⟨g⟩ := exists_cutoff
  obtain ⟨c, hc, hblocks⟩ := viscousMain_blocks g hG hS hP
  choose J b v hJ hb hb1 hv hlarge using hblocks
  let R : ℕ → ℝ := fun k => 2 * 9 ^ J k / b k
  let w : ℕ → Plane → Plane := fun k x => nestedFlow g (J k) 0 (b k • x)
  have hR : ∀ k, 0 ≤ R k := by
    intro k
    have hb0 := hb k
    dsimp only [R]
    positivity
  have hw : ∀ k x, ‖w k x‖ ≤ 4 :=
    fun k x => viscousMain_initial_bound g (J k) (b k • x)
  have hrad : ∀ k : ℕ, ∃ r : ℝ, R k ≤ r ∧
      ∀ (f w' : Plane → Plane) (u v' : ℝ → Plane → Plane) (a : Plane),
        (∀ x, ‖f x‖ ≤ 4) → (∀ x, ‖w' x‖ ≤ 4) →
        (∀ x, ‖x - a‖ ≤ r → f x = w' (x - a)) →
        IsMildSolution 1 f u → IsMildSolution 1 w' v' →
        ∀ t ∈ Icc 0 ((k : ℝ) + 1), ∀ x, ‖x‖ ≤ R k →
          ‖u t (x + a) - v' t x‖ ≤ 1 := by
    intro k
    exact viscousMain_radius hB (by positivity) (hR k)
  choose r hr hlocal using hrad
  obtain ⟨a, f, hf, hdiv, hbound, hagree, hfar⟩ :=
    viscousMain_assemble g hJ hb hb1 hr
  have hspace : IsBUCDivergenceFree f := viscousMain_buc hf hdiv hbound
  obtain ⟨u, hu, -⟩ := hG 1 one_pos f hspace
  refine ⟨c, hc, f, hf, hdiv, hfar, u, hu, fun t ht => ?_⟩
  let k : ℕ := ⌊t⌋₊
  have htk : t ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
    ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
  obtain ⟨x, hx, hx'⟩ := hlarge k t htk
  have hcmp : ‖u t (x + a k) - v k t x‖ ≤ 1 :=
    hlocal k f (w k) u (v k) (a k) hbound (hw k) (hagree k) hu (hv k)
      t ⟨ht, htk.2⟩ x hx
  have hnorm := norm_sub_norm_le (v k t x) (u t (x + a k))
  rw [norm_sub_rev] at hnorm
  refine ⟨x + a k, ?_⟩
  linarith only [hx', hcmp, hnorm]

/-! ### An arbitrary positive viscosity -/

/-- **Theorem 1.1 for `ν > 0`.** -/
theorem main_viscous (hG : GlobalMildSolutions) (hB : LinearVelocityBound)
    (hS : SmoothMildSolutions) (hP : VorticityMaximumPrinciple) {ν : ℝ} (hν : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ u₀ : Plane → Plane, SmoothWithBoundedDerivatives u₀ ∧
      (∀ x, divergence u₀ x = 0) ∧ ¬ MemLp u₀ 2 volume ∧
      ∃ u : ℝ → Plane → Plane, IsMildSolution ν u₀ u ∧
        ∀ t, 0 ≤ t → ENNReal.ofReal (c * Real.log (2 + t)) ≤ supNorm (u t) := by
  obtain ⟨c, hc, f, hf, hdiv, hfar, u, hu, hlarge⟩ :=
    viscousMain_unit hG hB hS hP
  let a : ℝ := Real.sqrt ν
  have ha : 0 < a := Real.sqrt_pos.2 hν
  have hb : 0 < a⁻¹ := inv_pos.2 ha
  have hν' : (1 : ℝ) * a / a⁻¹ = ν := by
    rw [one_mul, div_inv_eq_mul, ← pow_two]
    exact Real.sq_sqrt hν.le
  let u₀ : Plane → Plane := fun x => a • f (a⁻¹ • x)
  let v : ℝ → Plane → Plane := fun t x => a • u t (a⁻¹ • x)
  have hv : IsMildSolution ν u₀ v := by
    have h := IsMildSolution.rescale (show (0 : ℝ) < 1 from one_pos) ha hb hu
    rw [hν'] at h
    simpa only [mul_inv_cancel₀ ha.ne', one_mul] using h
  have hs : SmoothWithBoundedDerivatives u₀ :=
    viscousMain_smooth_scale hf a a⁻¹
  have hd : ∀ x, divergence u₀ x = 0 :=
    viscousMain_div_scale hf.1 hdiv a a⁻¹
  refine ⟨a * c, mul_pos ha hc, u₀, hs, hd, ?_, v, hv, fun t ht => ?_⟩
  · refine viscousMain_infinite_energy (viscousMain_uniformContinuous hs) ha
      (fun R => ?_)
    obtain ⟨y, hy, hy'⟩ := hfar (R / a)
    refine ⟨a • y, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ha.le, mul_comm]
      exact (div_le_iff₀ ha).1 hy
    · change a ≤ ‖a • f (a⁻¹ • (a • y))‖
      rw [inv_smul_smul₀ ha.ne', norm_smul, Real.norm_of_nonneg ha.le, hy']
      linarith
  · obtain ⟨y, hy⟩ := hlarge t ht
    have hcont : Continuous (v t) := (hv.mem_space t ht).uniformContinuous.continuous
    refine le_trans ?_ (ofReal_norm_le_supNorm hcont (a • y))
    apply ENNReal.ofReal_le_ofReal
    change a * c * Real.log (2 + t) ≤ ‖a • u t (a⁻¹ • (a • y))‖
    rw [inv_smul_smul₀ ha.ne', norm_smul, Real.norm_of_nonneg ha.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left hy ha.le

end NestedVortices
