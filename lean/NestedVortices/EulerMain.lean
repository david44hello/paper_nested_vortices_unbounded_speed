-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Nest
public import NestedVortices.FlowBounds
public import NestedVortices.DerivBounds
public import NestedVortices.Uniqueness
public import NestedVortices.Superposition

/-!
# The results for the Euler equations with scales going to infinity
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- `u^J` with its pressure and stream function. -/
theorem nestedFlow_compactEuler (g : Cutoff) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ p χ : ℝ → Plane → ℝ, CompactEuler (2 * 9 ^ J) (nestedFlow g J) p χ := by
  rw [nestedFlow_eq_levelField]
  exact levelField_compactEuler g _ _ (fun j => by positivity) (fun j => by ring) hJ

/-- A compactly supported smooth solution is the only solution with its data. -/
theorem CompactEuler.isTheSolution {r : ℝ} {W : ℝ → Plane → Plane} {q φ : ℝ → Plane → ℝ}
    (h : CompactEuler r W q φ) : IsTheSolution 0 (W 0) W := by
  refine isTheSolution_zero h.solution (fun t _ => h.isCanonicalPressure t) ?_
  let F : ℝ × Plane → Plane := fun z => W z.1 z.2
  have hF : ContDiff ℝ ∞ F := h.solution.smooth_velocity
  have hD : Continuous fun z : ℝ × Plane => fderiv ℝ (W z.1) z.2 := by
    have he : (fun z : ℝ × Plane => fderiv ℝ (W z.1) z.2) =
        fun z => (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ ℝ Plane) := by
      funext z
      exact (hasFDerivAt_slice (hF.differentiable (by simp) (z.1, z.2))).fderiv
    rw [he]
    exact (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  have hWD : Continuous fun z : ℝ × Plane =>
      (W z.1 z.2, fderiv ℝ (W z.1) z.2) :=
    hF.continuous.prodMk hD
  intro T
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : Plane) r)).exists_bound_of_continuousOn hWD.continuousOn
  refine ⟨max 0 M, fun t ht x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Plane) r
  · have h1 := hM (t, x) ⟨ht, hx⟩
    change ‖(W t x, fderiv ℝ (W t) x)‖ ≤ M at h1
    rw [Prod.norm_def] at h1
    have h2 := max_le_iff.1 h1
    exact ⟨h2.1.trans (le_max_right _ _), h2.2.trans (le_max_right _ _)⟩
  · have hx' : r < ‖x‖ := by simpa using hx
    have hW : ContDiff ℝ ∞ (W t) := contDiff_slice h.solution.smooth_velocity t
    have hzero : fderiv ℝ (W t) x = 0 :=
      fderiv_eq_zero_of_le_norm hW (fun y hy => (h.support t y hy).1) hx'.le
    rw [(h.support t x hx').1, hzero, norm_zero, norm_zero]
    exact ⟨le_max_left _ _, le_max_left _ _⟩

/-! ### Times and rescalings -/

lemma eulerMain_time_pos (J : ℕ) : 0 < alignTime J := by
  unfold alignTime
  positivity

lemma eulerMain_time_succ (J : ℕ) :
    alignTime (J + 1) = 9 * alignTime J := by
  unfold alignTime
  rw [pow_succ]
  ring

lemma eulerMain_time_large (J : ℕ) : (J : ℝ) + 1 ≤ alignTime J := by
  induction J with
  | zero =>
    rw [alignTime, pow_zero, mul_one, Nat.cast_zero]
    linarith [Real.pi_gt_three]
  | succ J ih =>
    rw [eulerMain_time_succ, Nat.cast_succ]
    have hJ : (0 : ℝ) ≤ J := by positivity
    linarith

/-- Locate a time between two consecutive alignment times, starting at level `k`. -/
lemma eulerMain_bracket {k : ℕ} {t : ℝ} (ht : alignTime k ≤ t) :
    ∃ J : ℕ, k ≤ J ∧ alignTime J ≤ t ∧ t < 9 * alignTime J := by
  classical
  have hex : ∃ n : ℕ, k ≤ n ∧ t < alignTime n := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ⟨n + k, by omega, ?_⟩
    have h1 := eulerMain_time_large (n + k)
    rw [Nat.cast_add] at h1
    have hk : (0 : ℝ) ≤ k := by positivity
    linarith
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hne : Nat.find hex ≠ k := by
    intro he
    rw [he] at h2
    exact (not_lt_of_ge ht) h2
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · have h3 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    by_contra hcon
    exact h3 ⟨by omega, not_le.1 hcon⟩
  · rw [← eulerMain_time_succ, show Nat.find hex - 1 + 1 = Nat.find hex by omega]
    exact h2

lemma eulerMain_initial_norm (g : Cutoff) (J : ℕ) (x : Plane) :
    ‖nestedFlow g J 0 x‖ ≤ 27 / 8 := by
  have h := norm_nestedFlow_le g J (t := 0) le_rfl x
  simp only [mul_zero, min_eq_right (by norm_num : (0 : ℝ) ≤ 2),
    Finset.sum_const_zero, add_zero] at h
  exact h

/-- The two factors in the spatial derivative of order `m` are `a` and `b^m`. -/
lemma eulerMain_deriv_le (g : Cutoff) (J m : ℕ) (t : ℝ) {a b : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (x : Plane) :
    ‖iteratedFDeriv ℝ m (fun y : Plane => a • nestedFlow g J t (b • y)) x‖ ≤
      ‖iteratedFDeriv ℝ m (nestedFlow g J t) (b • x)‖ := by
  have hu : ContDiff ℝ m (nestedFlow g J t) :=
    (contDiff_nestedFlow g J t).of_le (by exact_mod_cast le_top)
  have hv : ContDiff ℝ m fun y : Plane => nestedFlow g J t (b • y) :=
    hu.comp (contDiff_const_smul _)
  rw [iteratedFDeriv_const_smul_apply' hv.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hu, norm_smul, norm_smul,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (pow_nonneg hb.le m)]
  have hpow : b ^ m ≤ 1 := pow_le_one₀ hb.le hb1
  exact (mul_le_of_le_one_left (by positivity) ha1).trans
    (mul_le_of_le_one_left (norm_nonneg _) hpow)

/-- The initial derivative bounds, including the bound of order zero, are uniform
over the number of levels and all contractions. -/
lemma eulerMain_initial_derivatives (g : Cutoff) (m : ℕ) :
    ∃ C : ℝ, ∀ (J : ℕ) (a b : ℝ), 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → ∀ x : Plane,
      ‖iteratedFDeriv ℝ m (fun y : Plane => a • nestedFlow g J 0 (b • y)) x‖ ≤ C := by
  have hbase : ∃ C : ℝ, ∀ (J : ℕ) (x : Plane),
      ‖iteratedFDeriv ℝ m (nestedFlow g J 0) x‖ ≤ C := by
    cases m with
    | zero =>
      refine ⟨27 / 8, fun J x => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      exact eulerMain_initial_norm g J x
    | succ n =>
      obtain ⟨C, -, hC⟩ := exists_iteratedFDeriv_nestedFlow_le g
        (m := n + 1) (by omega)
      exact ⟨C, fun J x => hC J 0 x⟩
  obtain ⟨C, hC⟩ := hbase
  refine ⟨C, fun J a b ha ha1 hb hb1 x => ?_⟩
  exact (eulerMain_deriv_le g J m 0 ha ha1 hb hb1 x).trans (hC J (b • x))

lemma eulerMain_gradient_bound (g : Cutoff) :
    ∃ D : ℝ, ∀ (J : ℕ) (b : ℝ), 0 < b → b ≤ 1 → ∀ (t : ℝ) (x : Plane),
      ‖fderiv ℝ (fun y : Plane => nestedFlow g J t (b • y)) x‖ ≤ D := by
  obtain ⟨D, -, hD⟩ := exists_iteratedFDeriv_nestedFlow_le g (m := 1) le_rfl
  refine ⟨D, fun J b hb hb1 t x => ?_⟩
  have h1 := eulerMain_deriv_le g J 1 t (a := 1) one_pos le_rfl hb hb1 x
  simp only [one_smul] at h1
  have h2 : ‖iteratedFDeriv ℝ 1 (fun y : Plane => nestedFlow g J t (b • y)) x‖ ≤ D :=
    h1.trans (hD J t (b • x))
  rw [norm_iteratedFDeriv_one] at h2
  exact h2

lemma eulerMain_vorticity_smul {v : Plane → Plane} (hv : ContDiff ℝ ∞ v)
    (a b : ℝ) (x : Plane) :
    vorticity (fun y : Plane => a • v (b • y)) x = a * b * vorticity v (b • x) := by
  have h1 : HasFDerivAt (fun y : Plane => b • y) (b • ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul b
  have h2 : HasFDerivAt (fun y : Plane => v (b • y))
      ((fderiv ℝ v (b • x)).comp (b • ContinuousLinearMap.id ℝ Plane)) x :=
    HasFDerivAt.comp x ((hv.differentiable (by simp)) (b • x)).hasFDerivAt h1
  have h3 : HasFDerivAt (fun y : Plane => a • v (b • y))
      (a • ((fderiv ℝ v (b • x)).comp (b • ContinuousLinearMap.id ℝ Plane))) x :=
    h2.const_smul a
  have h4 : ∀ z : Plane, fderiv ℝ (fun y : Plane => a • v (b • y)) x z =
      a • (b • fderiv ℝ v (b • x) z) := by
    intro z
    rw [h3.fderiv]
    change a • (fderiv ℝ v (b • x) (b • z)) = _
    rw [map_smul]
  unfold vorticity
  rw [h4, h4]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- A convenient point on the circle where only the largest vortex is present. -/
lemma eulerMain_circle (g : Cutoff) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ x : Plane, ‖x‖ ≤ 2 * 9 ^ J ∧ ∀ t : ℝ, ‖nestedFlow g J t x‖ = 3 / 2 := by
  let x : Plane := (3 / 2 * (9 : ℝ) ^ J) • basisVec 0
  have hx : ‖x‖ = 3 / 2 * 9 ^ J := by
    dsimp only [x]
    rw [norm_smul, norm_basisVec, mul_one, Real.norm_of_nonneg (by positivity)]
  refine ⟨x, ?_, fun t => norm_nestedFlow_circle g hJ t hx⟩
  rw [hx]
  have h9 : (0 : ℝ) < 9 ^ J := by positivity
  linarith

/-- The image of a rescaled disc under multiplication by `b`. -/
lemma eulerMain_dist {b R : ℝ} (hb : 0 < b) {x y : Plane}
    (hy : y ∈ Metric.closedBall (b⁻¹ • x) R) :
    ‖b • y - x‖ ≤ b * R := by
  rw [mem_closedBall_iff_norm] at hy
  have he : b • (y - b⁻¹ • x) = b • y - x := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  rw [← he, norm_smul, Real.norm_of_nonneg hb.le]
  exact mul_le_mul_of_nonneg_left hy hb.le

/-! ### Integration on discs -/

lemma eulerMain_area (x : Plane) {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.closedBall x R) = Real.pi * R ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two]
  all_goals
    first
    | positivity
    | simp (disch := positivity) only [ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal] <;> ring

lemma eulerMain_integral_lower {v : Plane → Plane} (hv : Continuous v)
    {x : Plane} {R L : ℝ} (hR : 0 < R)
    (h : ∀ y ∈ Metric.closedBall x R, L ≤ ‖v y‖ ^ 2) :
    Real.pi * R ^ 2 * L ≤ ∫ y in Metric.closedBall x R, ‖v y‖ ^ 2 := by
  have hc : IntegrableOn (fun _ : Plane => L) (Metric.closedBall x R) volume :=
    integrableOn_const (isCompact_closedBall x R).measure_lt_top.ne
  have hi : IntegrableOn (fun y : Plane => ‖v y‖ ^ 2) (Metric.closedBall x R) volume :=
    (hv.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x R)
  have h1 := setIntegral_mono_on hc hi Metric.isClosed_closedBall.measurableSet h
  rw [setIntegral_const, smul_eq_mul, eulerMain_area x hR] at h1
  exact h1

lemma eulerMain_mean_lower {v : Plane → Plane} (hv : Continuous v)
    {K A : ℝ} (hK : 0 ≤ K) (hA : Real.sqrt K < A)
    {x : Plane} {R : ℝ} (hR : 0 < R)
    (h : ∀ y ∈ Metric.closedBall x R, A ≤ ‖v y‖) :
    K < (Real.pi * R ^ 2)⁻¹ * ∫ y in Metric.closedBall x R, ‖v y‖ ^ 2 := by
  have hA0 : 0 ≤ A := (Real.sqrt_nonneg K).trans hA.le
  have hsq : K < A ^ 2 := by
    have h1 : 0 < A - Real.sqrt K := sub_pos.2 hA
    have h2 : 0 < A + Real.sqrt K := by linarith [Real.sqrt_nonneg K]
    have h3 := mul_pos h1 h2
    nlinarith only [h3, Real.sq_sqrt hK]
  have hlow : Real.pi * R ^ 2 * A ^ 2 ≤
      ∫ y in Metric.closedBall x R, ‖v y‖ ^ 2 :=
    eulerMain_integral_lower hv hR fun y hy => pow_le_pow_left₀ hA0 (h y hy) 2
  refine hsq.trans_le ?_
  calc A ^ 2 = (Real.pi * R ^ 2)⁻¹ * (Real.pi * R ^ 2 * A ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-! ### The family of copies used for the logarithmic growth -/

/-- The rate of a copy whose alignment time is delayed by `i` units.
We allow every natural delay, including arbitrarily large delays at level one. -/
def eulerMain_rate (J i : ℕ) : ℝ :=
  alignTime J / (alignTime J + (i : ℝ))

lemma eulerMain_rate_bounds (J i : ℕ) :
    0 < eulerMain_rate J i ∧ eulerMain_rate J i ≤ 1 := by
  have hA := eulerMain_time_pos J
  unfold eulerMain_rate
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  exact le_add_of_nonneg_right (by positivity)

/-- The integer part of the delay gives a copy within one unit of alignment. -/
lemma eulerMain_delay {J : ℕ} {t : ℝ} (ht : alignTime J ≤ t) :
    ∃ i : ℕ, |eulerMain_rate J i * t - alignTime J| ≤ 1 := by
  let i : ℕ := ⌊t - alignTime J⌋₊
  have hi : (i : ℝ) ≤ t - alignTime J := Nat.floor_le (sub_nonneg.2 ht)
  have hi' : t - alignTime J < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hA := eulerMain_time_pos J
  obtain ⟨hb, hb1⟩ := eulerMain_rate_bounds J i
  have he : eulerMain_rate J i * (alignTime J + (i : ℝ)) = alignTime J := by
    unfold eulerMain_rate
    exact div_mul_cancel₀ _ (by positivity)
  have hdiff : eulerMain_rate J i * t - alignTime J =
      eulerMain_rate J i * (t - (alignTime J + (i : ℝ))) := by
    rw [mul_sub, he]
  have h0 : 0 ≤ t - (alignTime J + (i : ℝ)) := by linarith
  have h1 : t - (alignTime J + (i : ℝ)) ≤ 1 := by linarith
  refine ⟨i, ?_⟩
  rw [hdiff, abs_mul, abs_of_pos hb, abs_of_nonneg h0]
  exact (mul_le_of_le_one_right hb.le h1).trans hb1

/-- A uniform numerical constant in the lower logarithmic bound. -/
lemma eulerMain_log_le {J : ℕ} (hJ : 1 ≤ J) {t : ℝ} (ht : 0 ≤ t)
    (htJ : t ≤ 9 * alignTime J) :
    1 / 100 * Real.log (2 + t) ≤ (J : ℝ) / 2 := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h9 : (1 : ℝ) ≤ 9 ^ J := one_le_pow₀ (by norm_num)
  have h1 : 2 + t ≤ (2 + 9 * Real.pi) * 9 ^ J := by
    unfold alignTime at htJ
    linarith
  have h2 : Real.log (2 + t) ≤ Real.log (2 + 9 * Real.pi) + J * Real.log 9 := by
    have h := Real.log_le_log (by linarith : 0 < 2 + t) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    exact h
  have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + 9 * Real.pi)
  have h4 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9))
    (show (0 : ℝ) ≤ J by positivity)
  linarith [Real.pi_lt_four]

/-- The field contains an exact translated copy of each of the specified flows
on its entire original disc, with the corresponding change of spatial scale. -/
def eulerMain_copies (g : Cutoff) (u : ℝ → Plane → Plane) : Prop :=
  ∀ J : ℕ, 1 ≤ J → ∀ i : ℕ, ∃ a : Plane, ∀ (t : ℝ) (x : Plane),
    ‖x‖ ≤ 2 * 9 ^ J →
    u t ((eulerMain_rate J i)⁻¹ • x + a) =
      nestedFlow g J (eulerMain_rate J i * t) x

lemma eulerMain_lower_point {g : Cutoff} {u : ℝ → Plane → Plane}
    (hc : eulerMain_copies g u) (t : ℝ) (ht : 0 ≤ t) :
    ∃ x : Plane, 1 / 100 * Real.log (2 + t) ≤ ‖u t x‖ := by
  rcases le_total (alignTime 1) t with ht1 | ht1
  · obtain ⟨J, hJ, hJt, htJ⟩ := eulerMain_bracket ht1
    obtain ⟨i, hi⟩ := eulerMain_delay hJt
    obtain ⟨a, ha⟩ := hc J hJ i
    let s : ℝ := eulerMain_rate J i * t
    let x : Plane := centre J 0 s
    have hx : ‖x‖ ≤ 2 * 9 ^ J := by
      have h1 := norm_centre_sub_le (J := J) (j := 0) (m := J)
        (Nat.zero_le J) le_rfl s
      rw [centre_self, sub_zero] at h1
      have h2 : (0 : ℝ) < 9 ^ J := by positivity
      dsimp only [x]
      linarith
    refine ⟨(eulerMain_rate J i)⁻¹ • x + a, ?_⟩
    rw [ha t x hx]
    exact (eulerMain_log_le hJ ht htJ.le).trans (le_norm_nestedFlow_near g J hi)
  · obtain ⟨a, ha⟩ := hc 1 le_rfl 0
    obtain ⟨x, hx, hspeed⟩ := eulerMain_circle g (J := 1) le_rfl
    have hA := eulerMain_time_pos 1
    have hlog := eulerMain_log_le (J := 1) le_rfl ht
      (by linarith : t ≤ 9 * alignTime 1)
    rw [Nat.cast_one] at hlog
    refine ⟨(eulerMain_rate 1 0)⁻¹ • x + a, ?_⟩
    rw [ha t x hx, hspeed]
    linarith

/-! ### Infinite initial energy -/

/-- A small disc within the rigid part of the one-level vortex has speed at least one. -/
lemma eulerMain_one_core (g : Cutoff) (t : ℝ) {x : Plane}
    (hx : ‖x - (11 : ℝ) • basisVec 0‖ ≤ 1) :
    ‖x‖ ≤ 2 * 9 ^ (1 : ℕ) ∧ 1 ≤ ‖nestedFlow g 1 t x‖ := by
  have hq : ‖(11 : ℝ) • basisVec 0‖ = 11 := by
    rw [norm_smul, norm_basisVec, mul_one, Real.norm_of_nonneg (by norm_num)]
  have h1 := norm_sub_norm_le x ((11 : ℝ) • basisVec 0)
  have h2 := norm_sub_norm_le ((11 : ℝ) • basisVec 0) x
  rw [norm_sub_rev] at h2
  rw [hq] at h1 h2
  have hx1 : 9 ≤ ‖x‖ := by linarith
  have hx2 : ‖x‖ ≤ 3 / 2 * 9 ^ (1 : ℕ) := by
    rw [pow_one]
    linarith
  refine ⟨by rw [pow_one]; linarith, ?_⟩
  have he : nestedFlow g 1 t x = vortex g 1 x := by
    simp [nestedFlow]
  rw [he, vortex_of_core g hx2, norm_smul, norm_perp,
    Real.norm_of_nonneg (by positivity), pow_one, ← div_eq_inv_mul,
    le_div_iff₀ (by norm_num)]
  linarith

/-- The spatial dilations of the one-level vortex provide discs of arbitrary radius.
This uses only the agreement on each translated disc in the superposition theorem. -/
lemma eulerMain_large_discs {g : Cutoff} {u : ℝ → Plane → Plane}
    (hc : eulerMain_copies g u) {R : ℝ} (hR : 0 < R) :
    ∃ z : Plane, ∀ y ∈ Metric.closedBall z R, 1 ≤ ‖u 0 y‖ := by
  obtain ⟨i, hi⟩ := exists_nat_ge (alignTime 1 * R)
  let b : ℝ := eulerMain_rate 1 i
  have hb : 0 < b := (eulerMain_rate_bounds 1 i).1
  have hA := eulerMain_time_pos 1
  have hbR : b * R ≤ 1 := by
    change alignTime 1 / (alignTime 1 + (i : ℝ)) * R ≤ 1
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  obtain ⟨a, ha⟩ := hc 1 le_rfl i
  let q : Plane := (11 : ℝ) • basisVec 0
  refine ⟨b⁻¹ • q + a, fun y hy => ?_⟩
  have hy' : y - a ∈ Metric.closedBall (b⁻¹ • q) R := by
    rw [mem_closedBall_iff_norm] at hy ⊢
    rw [show y - a - b⁻¹ • q = y - (b⁻¹ • q + a) by abel]
    exact hy
  let x : Plane := b • (y - a)
  have hxq : ‖x - q‖ ≤ 1 := (eulerMain_dist hb hy').trans hbR
  obtain ⟨hx, hspeed⟩ := eulerMain_one_core g (b * 0) (x := x) hxq
  have he : u 0 (b⁻¹ • x + a) = nestedFlow g 1 (b * 0) x :=
    ha 0 x hx
  have hxy : b⁻¹ • x + a = y := by
    dsimp only [x]
    rw [smul_smul, inv_mul_cancel₀ hb.ne', one_smul, sub_add_cancel]
  rw [hxy] at he
  rw [he]
  exact hspeed

lemma eulerMain_not_memLp {g : Cutoff} {u : ℝ → Plane → Plane}
    (hc : eulerMain_copies g u) (hu : Continuous (u 0)) :
    ¬ MemLp (u 0) 2 volume := by
  intro hm
  have hint : Integrable (fun y : Plane => ‖u 0 y‖ ^ 2) volume :=
    hm.integrable_norm_pow two_ne_zero
  let E : ℝ := ∫ y, ‖u 0 y‖ ^ 2
  let R : ℝ := max 1 (E + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRE : E + 1 ≤ R := le_max_right _ _
  have hR : 0 < R := lt_of_lt_of_le one_pos hR1
  obtain ⟨z, hz⟩ := eulerMain_large_discs hc hR
  have hsq : ∀ y ∈ Metric.closedBall z R, (1 : ℝ) ≤ ‖u 0 y‖ ^ 2 := by
    intro y hy
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (hz y hy) 2
    simpa only [one_pow] using h1
  have hlow : Real.pi * R ^ 2 * 1 ≤ E := by
    refine (eulerMain_integral_lower hu hR hsq).trans ?_
    exact setIntegral_le_integral hint (ae_of_all _ fun y => sq_nonneg _)
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h3 : R ^ 2 ≤ Real.pi * R ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hpi
  linarith

/-! ### Superposition of a sequence of contracted nested flows -/

/-- Assemble any sequence of copies with rates in `(0,1]`. The upper logarithmic
bound and the bounds on bounded time intervals are uniform over this sequence. -/
lemma eulerMain_superpose (g : Cutoff) (J : ℕ → ℕ) (b : ℕ → ℝ)
    (hJ : ∀ k, 1 ≤ J k) (hb : ∀ k, 0 < b k ∧ b k ≤ 1) :
    ∃ C : ℝ, ∃ (u : ℝ → Plane → Plane) (p : ℝ → Plane → ℝ),
      SmoothWithBoundedDerivatives (u 0) ∧ IsSmoothEulerSolution u p ∧
      (∀ t, 0 ≤ t → IsCanonicalPressure (u t) (p t)) ∧ IsTheSolution 0 (u 0) u ∧
      (∀ t, 0 ≤ t → supNorm (u t) ≤ ENNReal.ofReal (C * Real.log (2 + t))) ∧
      ∀ k : ℕ, ∃ a : Plane, ∀ (t : ℝ) (x : Plane), ‖x‖ ≤ 2 * 9 ^ J k →
        u t ((b k)⁻¹ • x + a) = nestedFlow g (J k) (b k * t) x := by
  classical
  let r : ℕ → ℝ := fun k => 2 * 9 ^ J k / b k
  let W : ℕ → ℝ → Plane → Plane :=
    fun k t x => nestedFlow g (J k) (b k * t) (b k • x)
  have hr : ∀ k, 0 < r k := by
    intro k
    have hb0 := (hb k).1
    dsimp only [r]
    positivity
  have hw : ∀ k, ∃ q φ : ℝ → Plane → ℝ, CompactEuler (r k) (W k) q φ := by
    intro k
    obtain ⟨p, χ, hflow⟩ := nestedFlow_compactEuler g (hJ k)
    have hs := hflow.rescale (a := 1) one_pos (hb k).1
    simp only [one_mul, one_smul] at hs
    exact ⟨_, _, hs⟩
  choose q φ hq using hw
  obtain ⟨C, hC0, hC⟩ := exists_norm_nestedFlow_le_log
  obtain ⟨D, hD⟩ := eulerMain_gradient_bound g
  have hupper : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → ∀ x : Plane,
      ‖W k t x‖ ≤ C * Real.log (2 + t) := by
    intro k t ht x
    have h0 : 0 ≤ b k * t := mul_nonneg (hb k).1.le ht
    have h1 : b k * t ≤ t := mul_le_of_le_one_left ht (hb k).2
    have h2 : Real.log (2 + b k * t) ≤ Real.log (2 + t) :=
      Real.log_le_log (by linarith) (by linarith)
    exact (hC g (J k) (b k * t) h0 (b k • x)).trans
      (mul_le_mul_of_nonneg_left h2 hC0.le)
  have hbounded : ∀ T : ℝ, ∃ M : ℝ, ∀ k, ∀ t ∈ Icc 0 T, ∀ x,
      ‖W k t x‖ ≤ M ∧ ‖fderiv ℝ (W k t) x‖ ≤ M := by
    intro T
    refine ⟨max (C * Real.log (2 + T)) D, fun k t ht x => ?_⟩
    have hlog : Real.log (2 + t) ≤ Real.log (2 + T) :=
      Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    constructor
    · exact (hupper k t ht.1 x).trans
        ((mul_le_mul_of_nonneg_left hlog hC0.le).trans (le_max_left _ _))
    · have h1 : ‖fderiv ℝ (W k t) x‖ ≤ D :=
        hD (J k) (b k) (hb k).1 (hb k).2 (b k * t) x
      exact h1.trans (le_max_right _ _)
  have hinit : ∀ m : ℕ, ∃ M : ℝ, ∀ k x, ‖iteratedFDeriv ℝ m (W k 0) x‖ ≤ M := by
    intro m
    obtain ⟨M, hM⟩ := eulerMain_initial_derivatives g m
    refine ⟨M, fun k x => ?_⟩
    have h1 := hM (J k) 1 (b k) one_pos le_rfl (hb k).1 (hb k).2 x
    simp only [one_smul] at h1
    change ‖iteratedFDeriv ℝ m
      (fun y : Plane => nestedFlow g (J k) (b k * 0) (b k • y)) x‖ ≤ M
    rw [mul_zero]
    exact h1
  obtain ⟨a, u, p, hs, hp, hbu, hdu, hagree, hvalues⟩ :=
    exists_superposition hr hq hbounded hinit
  refine ⟨C, u, p, hdu, hs, hp, isTheSolution_zero hs hp hbu, ?_, ?_⟩
  · intro t ht
    have hu : Continuous (u t) := (contDiff_slice hs.smooth_velocity t).continuous
    refine supNorm_le_ofReal hu fun x => ?_
    rcases hvalues t x with hx | ⟨k, hk⟩
    · rw [hx, norm_zero]
      exact mul_nonneg hC0.le (Real.log_nonneg (by linarith))
    · rw [hk]
      exact hupper k t ht (x - a k)
  · intro k
    refine ⟨a k, fun t x hx => ?_⟩
    have hb0 := (hb k).1
    have hx' : ‖(b k)⁻¹ • x‖ ≤ r k := by
      dsimp only [r]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb0.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hb0.le)
    have he := hagree k t ((b k)⁻¹ • x) hx'
    change u t ((b k)⁻¹ • x + a k) =
      nestedFlow g (J k) (b k * t) (b k • ((b k)⁻¹ • x)) at he
    rw [smul_smul, mul_inv_cancel₀ hb0.ne', one_smul] at he
    exact he

/-- **Theorem 1.1 for `ν = 0`**, with the matching upper bound (4.6). -/
theorem main_euler :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ (u : ℝ → Plane → Plane) (p : ℝ → Plane → ℝ),
      SmoothWithBoundedDerivatives (u 0) ∧ ¬ MemLp (u 0) 2 volume ∧ IsSmoothEulerSolution u p ∧
      (∀ t, 0 ≤ t → IsCanonicalPressure (u t) (p t)) ∧ IsTheSolution 0 (u 0) u ∧
      ∀ t, 0 ≤ t → ENNReal.ofReal (c * Real.log (2 + t)) ≤ supNorm (u t) ∧
        supNorm (u t) ≤ ENNReal.ofReal (C * Real.log (2 + t)) := by
  obtain ⟨g⟩ := exists_cutoff
  let J : ℕ → ℕ := fun k => (Nat.unpair k).1 + 1
  let b : ℕ → ℝ := fun k => eulerMain_rate (J k) (Nat.unpair k).2
  have hJ : ∀ k, 1 ≤ J k := by
    intro k
    dsimp only [J]
    omega
  have hb : ∀ k, 0 < b k ∧ b k ≤ 1 :=
    fun k => eulerMain_rate_bounds (J k) (Nat.unpair k).2
  obtain ⟨C, u, p, hd, hs, hp, hsol, hupper, hcopy⟩ :=
    eulerMain_superpose g J b hJ hb
  have hc : eulerMain_copies g u := by
    intro j hj i
    let k : ℕ := Nat.pair (j - 1) i
    have hjk : J k = j := by
      dsimp only [J, k]
      rw [Nat.unpair_pair]
      exact Nat.sub_add_cancel hj
    have hik : (Nat.unpair k).2 = i := by
      dsimp only [k]
      rw [Nat.unpair_pair]
    have hbk : b k = eulerMain_rate j i := by
      change eulerMain_rate (J k) (Nat.unpair k).2 = _
      rw [hjk, hik]
    obtain ⟨a, ha⟩ := hcopy k
    refine ⟨a, fun t x hx => ?_⟩
    have hx' : ‖x‖ ≤ 2 * 9 ^ J k := by
      rw [hjk]
      exact hx
    have he := ha t x hx'
    rw [hjk, hbk] at he
    exact he
  have hinf : ¬ MemLp (u 0) 2 volume :=
    eulerMain_not_memLp hc hd.1.continuous
  refine ⟨1 / 100, by norm_num, C, u, p, hd, hinf, hs, hp, hsol, fun t ht => ?_⟩
  refine ⟨?_, hupper t ht⟩
  obtain ⟨x, hx⟩ := eulerMain_lower_point hc t ht
  have hu : Continuous (u t) := (contDiff_slice hs.smooth_velocity t).continuous
  exact (ENNReal.ofReal_le_ofReal hx).trans (ofReal_norm_le_supNorm hu x)

/-! ### Inflation -/

/-- **Corollary 1.2.** -/
theorem inflation_euler {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (u : ℝ → Plane → Plane) (p χ : ℝ → Plane → ℝ), CompactEuler r u p χ ∧
      supNorm (u 0) ≤ ENNReal.ofReal ε ∧
      ∃ t ∈ Ioo 0 ε, ENNReal.ofReal ε⁻¹ ≤ supNorm (u t) := by
  obtain ⟨g⟩ := exists_cutoff
  let a : ℝ := ε / 4
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (ε⁻¹ / a)
  have hJ0 : 0 < (J : ℝ) := lt_trans (by positivity : 0 < ε⁻¹ / a) hJ
  have hJ1 : 1 ≤ J := by
    have h : 0 < J := by exact_mod_cast hJ0
    omega
  have hspeed : ε⁻¹ ≤ a * (J : ℝ) := by
    have h1 := (div_lt_iff₀ ha).1 hJ
    rw [mul_comm] at h1
    exact h1.le
  let b : ℝ := alignTime J / (a * (ε / 2))
  have hA := eulerMain_time_pos J
  have hb : 0 < b := by
    dsimp only [b]
    positivity
  have htime : a * b * (ε / 2) = alignTime J := by
    calc a * b * (ε / 2) = b * (a * (ε / 2)) := by ring
      _ = alignTime J := div_mul_cancel₀ _ (by positivity)
  obtain ⟨p, χ, hflow⟩ := nestedFlow_compactEuler g hJ1
  have hres := hflow.rescale ha hb
  let u : ℝ → Plane → Plane :=
    fun t x => a • nestedFlow g J (a * b * t) (b • x)
  have hu : ∀ t : ℝ, Continuous (u t) :=
    fun t => (contDiff_slice hres.solution.smooth_velocity t).continuous
  refine ⟨_, u, _, _, hres, ?_, ε / 2, ⟨by linarith, by linarith⟩, ?_⟩
  · refine supNorm_le_ofReal (hu 0) fun x => ?_
    change ‖a • nestedFlow g J (a * b * 0) (b • x)‖ ≤ ε
    rw [mul_zero, norm_smul, Real.norm_of_nonneg ha.le]
    calc a * ‖nestedFlow g J 0 (b • x)‖ ≤ a * (27 / 8) :=
          mul_le_mul_of_nonneg_left (eulerMain_initial_norm g J (b • x)) ha.le
      _ ≤ ε := by
          dsimp only [a]
          linarith
  · let x : Plane := centre J 0 (alignTime J)
    refine le_trans ?_ (ofReal_norm_le_supNorm (hu (ε / 2)) (b⁻¹ • x))
    apply ENNReal.ofReal_le_ofReal
    change ε⁻¹ ≤ ‖a • nestedFlow g J (a * b * (ε / 2)) (b • (b⁻¹ • x))‖
    rw [htime, smul_smul, mul_inv_cancel₀ hb.ne', one_smul, norm_smul,
      Real.norm_of_nonneg ha.le]
    exact hspeed.trans
      (mul_le_mul_of_nonneg_left (le_norm_nestedFlow_alignTime g J) ha.le)

/-! ### Large mean square on discs -/

/-- At the specified time the spatial rescaling sends all the requested radii
to radii at most half the scale of level `J-d`. -/
lemma eulerMain_radius {J d : ℕ} (hd : d ≤ J) {b T R : ℝ} (hb : 0 < b)
    (hbT : b * T = 4 * alignTime J)
    (hR : R ≤ ((9 : ℝ) ^ d)⁻¹ / (8 * Real.pi) * T) :
    b * R ≤ 1 / 2 * 9 ^ (J - d) := by
  have hpow : (9 : ℝ) ^ J = 9 ^ (J - d) * 9 ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  calc b * R ≤ b * (((9 : ℝ) ^ d)⁻¹ / (8 * Real.pi) * T) :=
        mul_le_mul_of_nonneg_left hR hb.le
    _ = ((9 : ℝ) ^ d)⁻¹ / (8 * Real.pi) * (b * T) := by ring
    _ = 1 / 2 * 9 ^ (J - d) := by
        rw [hbT, alignTime, hpow]
        field_simp <;> ring

/-- A disc about the common point of the cores lies in the disc of level `J-d`. -/
lemma eulerMain_disc_speed (g : Cutoff) {J d : ℕ} (hJ : d + 1 ≤ J)
    {b R : ℝ} (hb : 0 < b) (hR : b * R ≤ 1 / 2 * 9 ^ (J - d))
    {y : Plane} (hy : y ∈ Metric.closedBall (b⁻¹ • centre J 0 (alignTime J)) R) :
    (d : ℝ) - 9 / 4 ≤ ‖nestedFlow g J (alignTime J) (b • y)‖ := by
  let m : ℕ := J - d
  have hm : 1 ≤ m := by
    dsimp only [m]
    omega
  have hmJ : m ≤ J := by
    dsimp only [m]
    omega
  have hdist : ‖b • y - centre J 0 (alignTime J)‖ ≤ 1 / 2 * 9 ^ m :=
    (eulerMain_dist hb hy).trans hR
  have hc := norm_centre_sub_le (J := J) (j := 0) (m := m)
    (Nat.zero_le m) hmJ (alignTime J)
  have h9 : (0 : ℝ) < 9 ^ m := by positivity
  have hnear : ‖b • y - centre J m (alignTime J)‖ ≤ 2 * 9 ^ m := by
    calc ‖b • y - centre J m (alignTime J)‖ =
        ‖(b • y - centre J 0 (alignTime J)) +
          (centre J 0 (alignTime J) - centre J m (alignTime J))‖ := by
            congr 1
            abel
      _ ≤ 1 / 2 * 9 ^ m + 9 / 8 * 9 ^ m :=
          (norm_add_le _ _).trans (add_le_add hdist hc)
      _ ≤ 2 * 9 ^ m := by linarith
  have hspeed := le_norm_nestedFlow_disc g hm hmJ hnear
  have he : (m : ℝ) = (J : ℝ) - d := by
    dsimp only [m]
    exact Nat.cast_sub (by omega : d ≤ J)
  rw [he] at hspeed
  linarith

/-- **Theorem 1.3 for `ν = 0`**, with the constant `c = 9^{-d}/(8π)`. -/
theorem discs_euler {K : ℝ} (hK : 1 ≤ K) {d : ℕ} (hd : 13 / 4 + 4 * Real.sqrt K < d) :
    ∃ (T₀ : ℝ) (B : ℕ → ℝ), ∀ T : ℝ, T₀ ≤ T →
      ∃ (r : ℝ) (u : ℝ → Plane → Plane) (p χ : ℝ → Plane → ℝ), CompactEuler r u p χ ∧
        ENNReal.ofReal (3 / 8) ≤ supNorm (u 0) ∧ supNorm (u 0) ≤ 1 ∧
        (∀ m x, ‖iteratedFDeriv ℝ m (u 0) x‖ ≤ B m) ∧
        (∃ x, 1 / 200 ≤ |vorticity (u 0) x|) ∧
        ∀ R : ℝ, 0 < R → R ≤ ((9 : ℝ) ^ d)⁻¹ / (8 * Real.pi) * T →
          ∃ x, K < (Real.pi * R ^ 2)⁻¹ * ∫ y in Metric.closedBall x R, ‖u T y‖ ^ 2 := by
  classical
  obtain ⟨g⟩ := exists_cutoff
  choose B hB using eulerMain_initial_derivatives g
  refine ⟨4 * alignTime (d + 1), B, fun T hT => ?_⟩
  have hT' : alignTime (d + 1) ≤ T / 4 := by linarith
  obtain ⟨J, hJ, h1, h2⟩ := eulerMain_bracket hT'
  have hJ1 : 1 ≤ J := by omega
  have hdJ : d ≤ J := by omega
  have hA := eulerMain_time_pos J
  have hT0 : 0 < T := by linarith
  let b : ℝ := 4 * alignTime J / T
  have hb : 0 < b := by
    dsimp only [b]
    positivity
  have hb1 : b ≤ 1 := by
    dsimp only [b]
    exact (div_le_one hT0).2 (by linarith)
  have hb9 : 1 / 9 ≤ b := by
    dsimp only [b]
    exact (le_div_iff₀ hT0).2 (by linarith)
  have hbT : b * T = 4 * alignTime J := div_mul_cancel₀ _ hT0.ne'
  have htime : (1 / 4 : ℝ) * b * T = alignTime J := by
    rw [mul_assoc, hbT]
    ring
  obtain ⟨p, χ, hflow⟩ := nestedFlow_compactEuler g hJ1
  have ha : 0 < (1 / 4 : ℝ) := by norm_num
  have ha1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hres := hflow.rescale ha hb
  let u : ℝ → Plane → Plane :=
    fun t x => (1 / 4 : ℝ) • nestedFlow g J (1 / 4 * b * t) (b • x)
  have hu : ∀ t : ℝ, Continuous (u t) :=
    fun t => (contDiff_slice hres.solution.smooth_velocity t).continuous
  have hu0 : u 0 = fun y : Plane => (1 / 4 : ℝ) • nestedFlow g J 0 (b • y) := by
    funext y
    dsimp only [u]
    rw [mul_zero]
  refine ⟨_, u, _, _, hres, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, -, hx⟩ := eulerMain_circle g hJ1
    refine le_trans ?_ (ofReal_norm_le_supNorm (hu 0) (b⁻¹ • x))
    apply ENNReal.ofReal_le_ofReal
    rw [hu0]
    change (3 / 8 : ℝ) ≤ ‖(1 / 4 : ℝ) • nestedFlow g J 0 (b • (b⁻¹ • x))‖
    rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul, norm_smul,
      Real.norm_of_nonneg ha.le, hx 0]
    norm_num
  · have hnorm : ∀ x : Plane, ‖u 0 x‖ ≤ 1 := by
      intro x
      rw [hu0]
      change ‖(1 / 4 : ℝ) • nestedFlow g J 0 (b • x)‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg ha.le]
      calc (1 / 4 : ℝ) * ‖nestedFlow g J 0 (b • x)‖ ≤ 1 / 4 * (27 / 8) :=
            mul_le_mul_of_nonneg_left (eulerMain_initial_norm g J (b • x)) ha.le
        _ ≤ 1 := by norm_num
    have h := supNorm_le_ofReal (hu 0) hnorm
    simpa only [ENNReal.ofReal_one] using h
  · intro m x
    rw [hu0]
    exact hB m J (1 / 4) b ha ha1 hb hb1 x
  · refine ⟨b⁻¹ • centre J 0 0, ?_⟩
    rw [hu0, eulerMain_vorticity_smul (contDiff_nestedFlow g J 0),
      smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    refine le_trans ?_ (le_abs_self _)
    calc (1 / 200 : ℝ) ≤ 1 / 4 * (1 / 9) * (2 / 9) := by norm_num
      _ ≤ 1 / 4 * b * vorticity (nestedFlow g J 0) (centre J 0 0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb9 ha.le)
            (le_vorticity_nestedFlow g hJ1) (by norm_num) (by positivity)
  · intro R hR hRT
    have hrad : b * R ≤ 1 / 2 * 9 ^ (J - d) :=
      eulerMain_radius hdJ hb hbT hRT
    let x : Plane := b⁻¹ • centre J 0 (alignTime J)
    let A : ℝ := ((d : ℝ) - 9 / 4) / 4
    have hK0 : 0 ≤ K := by linarith
    have hA' : Real.sqrt K < A := by
      dsimp only [A]
      linarith
    refine ⟨x, eulerMain_mean_lower (hu T) hK0 hA' hR ?_⟩
    intro y hy
    have hlow := eulerMain_disc_speed g hJ hb hrad (y := y) hy
    change A ≤ ‖(1 / 4 : ℝ) • nestedFlow g J (1 / 4 * b * T) (b • y)‖
    rw [htime, norm_smul, Real.norm_of_nonneg ha.le]
    dsimp only [A]
    linarith

end NestedVortices
