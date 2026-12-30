-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Calculus

/-!
# Norms in `L^q`, and series of functions with small supports
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### The `L²` norm and the integral of the square -/

section TwoNorm

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

lemma eLpNorm_two_eq {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp [Real.sqrt_eq_rpow]

lemma integral_norm_sq_le {f : α → E} {K : ℝ} (hK : 0 ≤ K)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal K) :
    Integrable (fun x => ‖f x‖ ^ 2) μ ∧ ∫ x, ‖f x‖ ^ 2 ∂μ ≤ K ^ 2 := by
  have hm : MemLp f 2 μ := 
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hm.integrable_norm_pow two_ne_zero, ?_⟩
  rw [eLpNorm_two_eq hm, ENNReal.ofReal_le_ofReal_iff hK] at h
  exact (Real.sqrt_le_left hK).1 h

lemma eLpNorm_two_le {f : α → E} (hf : AEStronglyMeasurable f μ) {K : ℝ} (hK : 0 ≤ K)
    (hi : Integrable (fun x => ‖f x‖ ^ 2) μ) (h : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ K ^ 2) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal K := by
  have hm : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf).2 hi
  rw [eLpNorm_two_eq hm]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left hK).2 h)

end TwoNorm

/-! ### Bounded functions with support in a disc -/

variable {E : Type*} [NormedAddCommGroup E]

/-- The area of the unit disc. -/
def unitArea : ℝ := volume.real (Metric.ball (0 : Plane) 1)

lemma unitArea_nonneg : 0 ≤ unitArea := measureReal_nonneg

lemma volume_closedBall_plane (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (r ^ 2 * unitArea) := by
  rw [Measure.addHaar_closedBall _ _ hr, unitArea, ENNReal.ofReal_mul (by positivity),
    ofReal_measureReal (measure_ball_lt_top).ne]
  simp

lemma eLpNorm_le_of_disc {f : Plane → E} (hf : AEStronglyMeasurable f volume) {c : Plane}
    {r M q : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) (hq : 1 ≤ q) (h : ∀ x, ‖f x‖ ≤ M)
    (hs : ∀ x, r < ‖x - c‖ → f x = 0) : eLpNorm f (ENNReal.ofReal q) volume
      ≤ ENNReal.ofReal (M * (r ^ 2 * unitArea) ^ q⁻¹) := by
  have hsub : Function.support f ⊆ Metric.closedBall c r := by
    intro x hx
    by_contra hcon
    rw [mem_closedBall_iff_norm, not_le] at hcon
    exact hx (hs x hcon)
  rw [← eLpNorm_restrict_eq_of_support_subset hf hsub]
  refine (eLpNorm_le_of_ae_bound hf.restrict (ae_of_all _ h)).trans ?_
  rw [Measure.restrict_apply_univ, volume_closedBall_plane c hr,
    ENNReal.toReal_ofReal (by linarith), ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (by positivity) unitArea_nonneg) (by positivity), mul_comm M,
    ENNReal.ofReal_mul (by have := unitArea_nonneg; positivity)]

/-! ### Series -/

/-- If a series of functions converges almost everywhere and the norms of its terms are summable,
then the distance of the partial sums to the sum is at most the tail of the series of norms. -/
lemma eLpNorm_partial_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → Plane → E}
    (hf : ∀ m, AEStronglyMeasurable (f m) volume) {a : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m)
    (ha : Summable a) (hfa : ∀ m, eLpNorm (f m) p volume ≤ ENNReal.ofReal (a m)) {F : Plane → E}
    (hF : AEStronglyMeasurable F volume)
    (hlim : ∀ᵐ x, Tendsto (fun n => ∑ m ∈ Finset.range n, f m x) atTop (𝓝 (F x))) (J : ℕ) :
    eLpNorm (fun x => ∑ m ∈ Finset.range J, f m x - F x) p volume
      ≤ ENNReal.ofReal (∑' m, a (m + J)) := by
  have hS : ∀ s : Finset ℕ, AEStronglyMeasurable (fun x => ∑ m ∈ s, f m x) volume := fun s =>
    Finset.aestronglyMeasurable_fun_sum s fun m _ => hf m
  have h1 : ∀ n : ℕ, eLpNorm (fun x => ∑ m ∈ Finset.range J, f m x
      - ∑ m ∈ Finset.range (n + J), f m x) p volume ≤ ENNReal.ofReal (∑' m, a (m + J)) := by
    intro n
    have h2 : (fun x => ∑ m ∈ Finset.range J, f m x - ∑ m ∈ Finset.range (n + J), f m x)
        = -∑ m ∈ Finset.range n, f (J + m) := by
      funext x
      rw [add_comm n J, Finset.sum_range_add]; simp
    rw [h2, eLpNorm_neg]
    calc _ ≤ ∑ m ∈ Finset.range n, eLpNorm (f (J + m)) p volume :=
          eLpNorm_sum_le hp
      _ ≤ ∑ m ∈ Finset.range n, ENNReal.ofReal (a (m + J)) :=
          Finset.sum_le_sum fun m _ => by rw [add_comm m J]; exact hfa _
      _ = ENNReal.ofReal (∑ m ∈ Finset.range n, a (m + J)) :=
          (ENNReal.ofReal_sum_of_nonneg fun m _ => ha0 _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal
          (((summable_nat_add_iff J).2 ha).sum_le_tsum _ fun m _ => ha0 _)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hS _).sub (hS _)) _ ((hS _).sub hF) ?_).trans
    ((liminf_le_liminf (Eventually.of_forall h1)).trans (by simp))
  filter_upwards [hlim] with x hx
  exact tendsto_const_nhds.sub (hx.comp (tendsto_add_atTop_nat J))

/-- The norm of the sum. -/
lemma eLpNorm_sum_limit_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → Plane → E}
    (hf : ∀ m, AEStronglyMeasurable (f m) volume) {a : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m)
    (ha : Summable a) (hfa : ∀ m, eLpNorm (f m) p volume ≤ ENNReal.ofReal (a m)) {F : Plane → E}
    (hF : AEStronglyMeasurable F volume)
    (hlim : ∀ᵐ x, Tendsto (fun n => ∑ m ∈ Finset.range n, f m x) atTop (𝓝 (F x))) :
    eLpNorm F p volume ≤ ENNReal.ofReal (∑' m, a m) := by
  have h := eLpNorm_partial_sub_le hp hf ha0 ha hfa hF hlim 0
  have h2 : (fun x => ∑ m ∈ Finset.range 0, f m x - F x) = -F := by funext x; simp
  rw [h2, eLpNorm_neg] at h
  simpa using h

/-! ### Continuity in time, uniformly in space -/

/-- A continuous function on space-time with support in a fixed disc is continuous in time,
uniformly in space. -/
lemma eventually_uniform_slice {G : ℝ × Plane → E} (hG : Continuous G) {r : ℝ}
    (hs : ∀ t x, r < ‖x‖ → G (t, x) = 0) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x, ‖G (s, x) - G (t, x)‖ ≤ ε := by
  haveI : CompactSpace (Metric.closedBall (0 : Plane) r) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have h := Continuous.tendstoUniformly
    (fun (s : ℝ) (x : Metric.closedBall (0 : Plane) r) => G (s, x)) (by
      change Continuous fun z : ℝ × Metric.closedBall (0 : Plane) r => G (z.1, z.2)
      fun_prop) t
  rw [Metric.tendstoUniformly_iff] at h
  filter_upwards [h ε hε] with s hs' x
  by_cases hx : ‖x‖ ≤ r
  · have := hs' ⟨x, by simpa using hx⟩
    rw [dist_comm, dist_eq_norm] at this; exact this.le
  · rw [hs s x (not_le.1 hx), hs t x (not_le.1 hx), sub_self, norm_zero]; exact hε.le

end NestedVortices
