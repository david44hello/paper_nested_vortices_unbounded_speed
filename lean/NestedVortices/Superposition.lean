-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.SmoothToWeak

/-!
# Rescaling, and flows with disjoint supports side by side
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Rescaling -/

lemma superposition_fderiv_scale {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (a b : ℝ) (x : E) :
    fderiv ℝ (fun y : E => a • f (b • y)) x =
      (a * b) • fderiv ℝ f (b • x) := by
  have hc : ContDiff ℝ ∞ (fun y : E => f (b • y)) :=
    hf.comp (contDiff_const_smul b)
  have hd : HasFDerivAt (fun y : E => a • f (b • y))
      (a • fderiv ℝ (fun y : E => f (b • y)) x) x :=
    (hc.differentiable (by simp) x).hasFDerivAt.const_smul a
  have he : fderiv ℝ (fun y : E => f (b • y)) x =
      b • fderiv ℝ f (b • x) := fderiv_comp_smul b
  rw [hd.fderiv, he, smul_smul]

lemma superposition_deriv_scale {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (a b t : ℝ) :
    deriv (fun s => a • f (b * s)) t = (a * b) • deriv f (b * t) := by
  change fderiv ℝ (fun s : ℝ => a • f (b • s)) t 1 =
    (a * b) • fderiv ℝ f (b • t) 1
  rw [superposition_fderiv_scale hf a b t]; rfl

lemma superposition_gradient_scale {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) (x : Plane) :
    gradient (fun y : Plane => a * f (b • y)) x =
      (a * b) • gradient f (b • x) := by
  have hd : fderiv ℝ (fun y : Plane => a * f (b • y)) x =
      (a * b) • fderiv ℝ f (b • x) :=
    superposition_fderiv_scale hf a b x
  unfold gradient
  rw [hd, map_smul]

/-- If `W` solves the Euler equations, so does `a W(bx, abt)`. -/
theorem CompactEuler.rescale {r : ℝ} {W : ℝ → Plane → Plane} {q φ : ℝ → Plane → ℝ}
    (h : CompactEuler r W q φ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    CompactEuler (r / b) (fun t x => a • W (a * b * t) (b • x))
      (fun t x => a ^ 2 * q (a * b * t) (b • x)) (fun t x => a / b * φ (a * b * t) (b • x)) := by
  have hz : ContDiff ℝ ∞ (fun z : ℝ × Plane => (a * b * z.1, b • z.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk (ContDiff.const_smul b contDiff_snd)
  have hχ : ContDiff ℝ ∞
      (fun z : ℝ × Plane => a / b * φ (a * b * z.1) (b • z.2)) :=
    contDiff_const.mul (h.smooth_stream.comp hz)
  have hstream : ∀ t x, a • W (a * b * t) (b • x) =
      perp (gradient (fun y : Plane => a / b * φ (a * b * t) (b • y)) x) := by
    intro t x
    have hφ : ContDiff ℝ ∞ (φ (a * b * t)) :=
      contDiff_slice h.smooth_stream (a * b * t)
    rw [superposition_gradient_scale hφ (a / b) b x, div_mul_cancel₀ a hb.ne',
      perp_smul, h.stream]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hχ, hstream, ?_⟩
  · exact ContDiff.const_smul a (h.solution.smooth_velocity.comp hz)
  · exact contDiff_const.mul (h.solution.smooth_pressure.comp hz)
  · intro t x
    have hW : ContDiff ℝ ∞ (W (a * b * t)) :=
      contDiff_slice h.solution.smooth_velocity (a * b * t)
    have hq : ContDiff ℝ ∞ (q (a * b * t)) :=
      contDiff_slice h.solution.smooth_pressure (a * b * t)
    have ht : ContDiff ℝ ∞ (fun s => W s (b • x)) :=
      h.solution.smooth_velocity.comp (contDiff_id.prodMk contDiff_const)
    have dt : deriv (fun s => a • W (a * b * s) (b • x)) t =
        (a ^ 2 * b) • deriv (fun s => W s (b • x)) (a * b * t) := by
      rw [show a ^ 2 * b = a * (a * b) by ring]
      exact superposition_deriv_scale ht a (a * b) t
    have dx : fderiv ℝ (fun y : Plane => a • W (a * b * t) (b • y)) x
          (a • W (a * b * t) (b • x)) =
        (a ^ 2 * b) • fderiv ℝ (W (a * b * t)) (b • x)
          (W (a * b * t) (b • x)) := by
      rw [superposition_fderiv_scale hW a b x]
      change (a * b) • fderiv ℝ (W (a * b * t)) (b • x) (a • W (a * b * t) (b • x)) = _
      rw [map_smul, smul_smul, show a * b * a = a ^ 2 * b by ring]
    rw [dt, dx, superposition_gradient_scale hq (a ^ 2) b x, ← smul_add,
      h.solution.momentum, smul_neg]
  · intro t x
    have he : (fun y : Plane => a • W (a * b * t) (b • y)) =
        fun y => perp (gradient (fun z : Plane => a / b * φ (a * b * t) (b • z)) y) :=
      funext (hstream t)
    rw [he]
    exact divergence_perp_gradient (contDiff_slice hχ t) x
  · intro t x hx
    have hy : r < ‖b • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hb.le, mul_comm]
      exact (div_lt_iff₀ hb).1 hx
    obtain ⟨hw, hq, hφ⟩ := h.support (a * b * t) (b • x) hy
    exact ⟨by rw [hw, smul_zero], by rw [hq, mul_zero], by rw [hφ, mul_zero]⟩

/-! ### Separated discs and the choice of a local field -/

/-- Place the discs on the positive first coordinate axis, with a gap of two
between consecutive discs. -/
lemma superposition_centres {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) :
    ∃ a : ℕ → Plane, (∀ k : ℕ, (k : ℝ) + r k ≤ ‖a k‖) ∧
      ∀ i j : ℕ, i < j → r i + r j + 2 ≤ dist (a j) (a i) := by
  let L : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, (2 * r i + 2)
  have hstep : ∀ k, L (k + 1) = L k + (2 * r k + 2) := by
    intro k
    simp only [L, Finset.sum_range_succ]
  have hm : Monotone L := by
    apply monotone_nat_of_le_succ
    intro k
    rw [hstep k]
    linarith [hr k]
  have hL : ∀ k : ℕ, (k : ℝ) ≤ L k := by
    intro k
    induction k with
    | zero => simp [L]
    | succ k ih =>
      change ((k + 1 : ℕ) : ℝ) ≤ L (k + 1)
      rw [hstep k, Nat.cast_add, Nat.cast_one]
      linarith [hr k]
  refine ⟨fun k => (L k + r k) • basisVec 0, ?_, ?_⟩
  · intro k
    rw [norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    linarith [hL k]
  · intro i j hij
    have hnext : L (i + 1) ≤ L j := hm hij
    rw [hstep i] at hnext
    rw [dist_eq_norm, ← sub_smul, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    linarith

/-- Choose the index of the disc whose open unit neighbourhood contains `x`,
using index zero when there is no such disc. Near `x`, a change of the chosen
index is possible only outside all the closed discs. -/
lemma superposition_selector {r : ℕ → ℝ} {a : ℕ → Plane}
    (ha : ∀ k : ℕ, (k : ℝ) + r k ≤ ‖a k‖)
    (hsep : ∀ i j : ℕ, i < j → r i + r j + 2 ≤ dist (a j) (a i)) :
    ∃ s : Plane → ℕ, (∀ x, (s x : ℝ) ≤ ‖x‖ + 1) ∧
      (∀ x k, ‖x - a k‖ ≤ r k → s x = k) ∧
      ∀ x : Plane, ∀ᶠ y in 𝓝 x, s y = s x ∨ ∀ k, r k < ‖y - a k‖ := by
  classical
  have hlt : ∀ (x : Plane) (i j : ℕ), dist x (a i) < r i + 1 →
      dist x (a j) < r j + 1 → ¬ i < j := by
    intro x i j hi hj hij
    have h := (hsep i j hij).trans (dist_triangle (a j) x (a i))
    rw [dist_comm (a j) x] at h
    linarith
  have hsel : ∀ x : Plane, ∃ i : ℕ, (i : ℝ) ≤ ‖x‖ + 1 ∧
      ∀ j, dist x (a j) < r j + 1 → i = j := by
    intro x
    by_cases hex : ∃ i, dist x (a i) < r i + 1
    · obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_, fun j hj =>
        le_antisymm (not_lt.1 (hlt x j i hj hi)) (not_lt.1 (hlt x i j hi hj))⟩
      have h := norm_sub_norm_le (a i) x
      rw [← dist_eq_norm, dist_comm (a i) x] at h
      linarith [ha i]
    · refine ⟨0, ?_, fun j hj => (hex ⟨j, hj⟩).elim⟩
      rw [Nat.cast_zero]
      exact add_nonneg (norm_nonneg _) zero_le_one
  let s : Plane → ℕ := fun x => Classical.choose (hsel x)
  have hbound : ∀ x, (s x : ℝ) ≤ ‖x‖ + 1 :=
    fun x => (Classical.choose_spec (hsel x)).1
  have hnear : ∀ x j, dist x (a j) < r j + 1 → s x = j :=
    fun x => (Classical.choose_spec (hsel x)).2
  refine ⟨s, hbound, ?_, ?_⟩
  · intro x k hx
    apply hnear x k
    rw [dist_eq_norm]
    linarith
  · intro x
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    rw [Metric.mem_ball, dist_comm y x] at hy
    by_cases h : ∃ k, ‖y - a k‖ ≤ r k
    · obtain ⟨k, hk⟩ := h
      have hd : dist y (a k) ≤ r k := by rwa [dist_eq_norm]
      have e1 : s y = k := hnear y k (by linarith)
      have e2 : s x = k := hnear x k (by linarith [dist_triangle x y (a k)])
      exact Or.inl (e1.trans e2.symm)
    · right
      intro k
      exact lt_of_not_ge (fun hk => h ⟨k, hk⟩)

/-! ### Locality of the superposition -/

/-- The selected field agrees locally in space, for all times, with the
translate of one fixed member of the family. -/
lemma superposition_local {E : Type*} [Zero E]
    {r : ℕ → ℝ} {a : ℕ → Plane} {s : Plane → ℕ}
    (hs : ∀ x : Plane, ∀ᶠ y in 𝓝 x, s y = s x ∨ ∀ k, r k < ‖y - a k‖)
    {f : ℕ → ℝ → Plane → E}
    (hf : ∀ k t y, r k < ‖y‖ → f k t y = 0) (x : Plane) :
    ∀ᶠ y in 𝓝 x, ∀ t,
      f (s y) t (y - a (s y)) = f (s x) t (y - a (s x)) := by
  filter_upwards [hs x] with y hy t
  rcases hy with he | hout
  · rw [he]
  · rw [hf (s y) t _ (hout (s y)), hf (s x) t _ (hout (s x))]

lemma superposition_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ → ℝ} {a : ℕ → Plane} {s : Plane → ℕ}
    (hs : ∀ x : Plane, ∀ᶠ y in 𝓝 x, s y = s x ∨ ∀ k, r k < ‖y - a k‖)
    {f : ℕ → ℝ → Plane → E}
    (hf : ∀ k t y, r k < ‖y‖ → f k t y = 0)
    (hc : ∀ k, ContDiff ℝ ∞ (fun z : ℝ × Plane => f k z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => f (s z.2) z.1 (z.2 - a (s z.2))) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have htrans : ContDiff ℝ ∞
      (fun w : ℝ × Plane => (w.1, w.2 - a (s z.2))) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have hfixed : ContDiff ℝ ∞
      (fun w : ℝ × Plane => f (s z.2) w.1 (w.2 - a (s z.2))) :=
    (hc (s z.2)).comp htrans
  have hlim : Tendsto (fun w : ℝ × Plane => w.2) (𝓝 z) (𝓝 z.2) :=
    continuous_snd.tendsto z
  have he : (fun w : ℝ × Plane => f (s w.2) w.1 (w.2 - a (s w.2))) =ᶠ[𝓝 z]
      fun w => f (s z.2) w.1 (w.2 - a (s z.2)) := by
    filter_upwards [hlim.eventually (superposition_local hs hf z.2)] with w hw
    exact hw w.1
  exact hfixed.contDiffAt.congr_of_eventuallyEq he

lemma superposition_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ → ℝ} {a : ℕ → Plane} {s : Plane → ℕ}
    (hs : ∀ x : Plane, ∀ᶠ y in 𝓝 x, s y = s x ∨ ∀ k, r k < ‖y - a k‖)
    {f : ℕ → ℝ → Plane → E}
    (hf : ∀ k t y, r k < ‖y‖ → f k t y = 0) (t : ℝ) (x : Plane) :
    fderiv ℝ (fun y => f (s y) t (y - a (s y))) x =
      fderiv ℝ (f (s x) t) (x - a (s x)) := by
  have he : (fun y => f (s y) t (y - a (s y))) =ᶠ[𝓝 x]
      fun y => f (s x) t (y - a (s x)) := by
    filter_upwards [superposition_local hs hf x] with y hy using hy t
  rw [he.fderiv_eq]
  simp only [sub_eq_add_neg]
  exact fderiv_comp_add_right (-a (s x))

lemma superposition_iteratedFDeriv
    {r : ℕ → ℝ} {a : ℕ → Plane} {s : Plane → ℕ}
    (hs : ∀ x : Plane, ∀ᶠ y in 𝓝 x, s y = s x ∨ ∀ k, r k < ‖y - a k‖)
    {W : ℕ → ℝ → Plane → Plane}
    (hW : ∀ k t y, r k < ‖y‖ → W k t y = 0)
    (m : ℕ) (t : ℝ) (x : Plane) :
    iteratedFDeriv ℝ m (fun y => W (s y) t (y - a (s y))) x =
      iteratedFDeriv ℝ m (W (s x) t) (x - a (s x)) := by
  have he : (fun y => W (s y) t (y - a (s y))) =ᶠ[𝓝 x]
      fun y => W (s x) t (y - a (s x)) := by
    filter_upwards [superposition_local hs hW x] with y hy using hy t
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he m).self_of_nhds, iteratedFDeriv_comp_sub]

/-- The local selection of translated solutions gives a smooth solution
together with its stream function. -/
lemma superposition_solution {r : ℕ → ℝ} {W : ℕ → ℝ → Plane → Plane}
    {q φ : ℕ → ℝ → Plane → ℝ} (h : ∀ k, CompactEuler (r k) (W k) (q k) (φ k))
    {a : ℕ → Plane} {s : Plane → ℕ}
    (hs : ∀ x : Plane, ∀ᶠ y in 𝓝 x, s y = s x ∨ ∀ k, r k < ‖y - a k‖) :
    IsSmoothEulerSolution
        (fun t x => W (s x) t (x - a (s x)))
        (fun t x => q (s x) t (x - a (s x))) ∧
      ContDiff ℝ ∞ (fun z : ℝ × Plane => φ (s z.2) z.1 (z.2 - a (s z.2))) ∧
      ∀ t x, W (s x) t (x - a (s x)) =
        perp (gradient (fun y => φ (s y) t (y - a (s y))) x) := by
  have hW : ∀ k t y, r k < ‖y‖ → W k t y = 0 :=
    fun k t y hy => ((h k).support t y hy).1
  have hq : ∀ k t y, r k < ‖y‖ → q k t y = 0 :=
    fun k t y hy => ((h k).support t y hy).2.1
  have hφ : ∀ k t y, r k < ‖y‖ → φ k t y = 0 :=
    fun k t y hy => ((h k).support t y hy).2.2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact superposition_contDiff hs hW (fun k => (h k).solution.smooth_velocity)
  · exact superposition_contDiff hs hq (fun k => (h k).solution.smooth_pressure)
  · intro t x
    unfold gradient
    rw [superposition_fderiv hs hW t x, superposition_fderiv hs hq t x]
    exact (h (s x)).solution.momentum t (x - a (s x))
  · intro t x
    unfold divergence
    rw [superposition_fderiv hs hW t x]
    exact (h (s x)).solution.divergence_free t (x - a (s x))
  · exact superposition_contDiff hs hφ (fun k => (h k).smooth_stream)
  · intro t x
    unfold gradient
    rw [superposition_fderiv hs hφ t x]
    exact (h (s x)).stream t (x - a (s x))

/-- If the selected indices are bounded, the glued velocity, pressure and
stream function have support in a common disc. -/
lemma superposition_compact {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    {W : ℕ → ℝ → Plane → Plane} {q φ : ℕ → ℝ → Plane → ℝ}
    (h : ∀ k, CompactEuler (r k) (W k) (q k) (φ k))
    {a : ℕ → Plane} {s : Plane → ℕ}
    (hs : ∀ x : Plane, ∀ᶠ y in 𝓝 x, s y = s x ∨ ∀ k, r k < ‖y - a k‖)
    (n : ℕ) (hsn : ∀ x, s x ≤ n) :
    ∃ R : ℝ, CompactEuler R
      (fun t x => W (s x) t (x - a (s x)))
      (fun t x => q (s x) t (x - a (s x)))
      (fun t x => φ (s x) t (x - a (s x))) := by
  obtain ⟨hsol, hstream, he⟩ := superposition_solution h hs
  let R : ℝ := ∑ k ∈ Finset.range (n + 1), (‖a k‖ + r k)
  have hR : ∀ k, k ≤ n → ‖a k‖ + r k ≤ R := by
    intro k hk
    exact Finset.single_le_sum (f := fun j => ‖a j‖ + r j)
      (fun j _ => add_nonneg (norm_nonneg _) (hr j).le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨R, hsol, hstream, he, ?_⟩
  intro t x hx
  have hy : r (s x) < ‖x - a (s x)‖ := by
    linarith [hR (s x) (hsn x), norm_sub_norm_le x (a (s x))]
  exact (h (s x)).support t (x - a (s x)) hy

/-! ### Passage to the limit in the canonical pressure identity -/

/-- Dominated convergence for one component of the quadratic velocity term. -/
lemma superposition_integral_limit {v : Plane → Plane} {V : ℕ → Plane → Plane}
    (hc : ∀ n, Continuous (V n)) {M : ℝ} (hb : ∀ n x, ‖V n x‖ ≤ M)
    (he : ∀ x, ∀ᶠ n in atTop, V n x = v x)
    (i j : Fin 2) {g : Plane → ℝ} (hg : Integrable g volume) :
    Tendsto (fun n => ∫ x, V n x i * V n x j * g x) atTop
      (𝓝 (∫ x, v x i * v x j * g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => M * M * ‖g x‖)
    (fun n => ?_) (hg.norm.const_mul (M * M)) (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · have hcoord : ∀ k : Fin 2, Continuous (fun x => V n x k) :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).continuous.comp (hc n)
    have hm : AEStronglyMeasurable (fun x => V n x i * V n x j) volume :=
      ((hcoord i).mul (hcoord j)).aestronglyMeasurable
    exact hm.mul hg.aestronglyMeasurable
  · have hcoord : ∀ k : Fin 2, ‖V n x k‖ ≤ M := by
      intro k
      rw [Real.norm_eq_abs]
      exact (norm_apply_le (V n x) k).trans (hb n x)
    have hM : 0 ≤ M := (norm_nonneg _).trans (hb n x)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hcoord i) (hcoord j) (norm_nonneg _) hM) (norm_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [he x] with n hn
    rw [hn]

/-- Canonical pressure passes to a limit when the approximants eventually
agree with the limit on each bounded set and have a common velocity bound. -/
lemma superposition_pressure_limit {v : Plane → Plane} {p : Plane → ℝ}
    (hp : Continuous p) {V : ℕ → Plane → Plane} {P : ℕ → Plane → ℝ}
    (hv : ∀ n, Continuous (V n)) (hcan : ∀ n, IsCanonicalPressure (V n) (P n))
    {M : ℝ} (hb : ∀ n x, ‖V n x‖ ≤ M)
    (he : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ x : Plane, ‖x‖ ≤ R →
      V n x = v x ∧ P n x = p x) :
    IsCanonicalPressure v p := by
  refine ⟨hp.locallyIntegrable, fun N hN hc hzero hij => ?_⟩
  have hpoint : ∀ x, ∀ᶠ n in atTop, V n x = v x := by
    intro x
    filter_upwards [he ‖x‖] with n hn
    exact (hn x le_rfl).1
  have hleft : Tendsto (fun n => ∫ x, P n x * Δ N x) atTop
      (𝓝 (∫ x, p x * Δ N x)) := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Plane)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he R] with n hn
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change p x * Δ N x = P n x * Δ N x
    by_cases hx : Δ N x = 0
    · simp only [hx, mul_zero]
    · have hxR := hR (subset_tsupport (Δ N) hx)
      rw [mem_closedBall_zero_iff] at hxR
      rw [(hn x hxR).2]
  have hterm : ∀ i j : Fin 2,
      Tendsto (fun n => ∫ x, V n x i * V n x j * secondPartial i j N x) atTop
        (𝓝 (∫ x, v x i * v x j * secondPartial i j N x)) := by
    intro i j
    exact superposition_integral_limit hv hb hpoint i j (hij i j)
  have hsum : Tendsto
      (fun n => ∑ i, ∑ j, ∫ x, V n x i * V n x j * secondPartial i j N x)
      atTop (𝓝 (∑ i, ∑ j, ∫ x, v x i * v x j * secondPartial i j N x)) := by
    simp only [Fin.sum_univ_two]
    exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
  have heq : (fun n => ∫ x, P n x * Δ N x) =
      (fun n => -∑ i, ∑ j, ∫ x, V n x i * V n x j * secondPartial i j N x) :=
    funext fun n => (hcan n).2 N hN hc hzero hij
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hsum.neg

/-- Truncate the chosen index at `n`. The resulting field consists of the
first `n + 1` translated solutions and has a canonical pressure. -/
lemma superposition_truncated {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    {W : ℕ → ℝ → Plane → Plane} {q φ : ℕ → ℝ → Plane → ℝ}
    (h : ∀ k, CompactEuler (r k) (W k) (q k) (φ k))
    {a : ℕ → Plane} {s : Plane → ℕ}
    (hs : ∀ x : Plane, ∀ᶠ y in 𝓝 x, s y = s x ∨ ∀ k, r k < ‖y - a k‖)
    (n : ℕ) (t : ℝ) :
    Continuous (fun x => W (min (s x) n) t (x - a (min (s x) n))) ∧
      IsCanonicalPressure
        (fun x => W (min (s x) n) t (x - a (min (s x) n)))
        (fun x => q (min (s x) n) t (x - a (min (s x) n))) := by
  let c : Plane → ℕ := fun x => min (s x) n
  have hc : ∀ x : Plane, ∀ᶠ y in 𝓝 x, c y = c x ∨ ∀ k, r k < ‖y - a k‖ := by
    intro x
    filter_upwards [hs x] with y hy
    rcases hy with he | hout
    · exact Or.inl (congrArg (fun i : ℕ => min i n) he)
    · exact Or.inr hout
  have hcn : ∀ x, c x ≤ n := fun x => min_le_right _ _
  obtain ⟨R, hR⟩ := superposition_compact hr h hc n hcn
  exact ⟨(contDiff_slice hR.solution.smooth_velocity t).continuous,
    hR.isCanonicalPressure t⟩

lemma superposition_pressure {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    {W : ℕ → ℝ → Plane → Plane} {q φ : ℕ → ℝ → Plane → ℝ}
    (h : ∀ k, CompactEuler (r k) (W k) (q k) (φ k))
    {a : ℕ → Plane} {s : Plane → ℕ}
    (hs : ∀ x : Plane, ∀ᶠ y in 𝓝 x, s y = s x ∨ ∀ k, r k < ‖y - a k‖)
    (hbound : ∀ x, (s x : ℝ) ≤ ‖x‖ + 1)
    (t : ℝ) {M : ℝ} (hM : ∀ k x, ‖W k t x‖ ≤ M) :
    IsCanonicalPressure
      (fun x => W (s x) t (x - a (s x)))
      (fun x => q (s x) t (x - a (s x))) := by
  let c : ℕ → Plane → ℕ := fun n x => min (s x) n
  let V : ℕ → Plane → Plane := fun n x => W (c n x) t (x - a (c n x))
  let P : ℕ → Plane → ℝ := fun n x => q (c n x) t (x - a (c n x))
  have hfin : ∀ n, Continuous (V n) ∧ IsCanonicalPressure (V n) (P n) :=
    fun n => superposition_truncated hr h hs n t
  have hsol := (superposition_solution h hs).1
  have hp : Continuous (fun x => q (s x) t (x - a (s x))) :=
    (contDiff_slice hsol.smooth_pressure t).continuous
  have hv : ∀ n x, ‖V n x‖ ≤ M :=
    fun n x => hM (c n x) (x - a (c n x))
  refine superposition_pressure_limit (V := V) (P := P) hp
    (fun n => (hfin n).1) (fun n => (hfin n).2) hv ?_
  intro R
  obtain ⟨N, hN⟩ := exists_nat_gt (R + 1)
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  have hle : (s x : ℝ) ≤ (N : ℝ) := by
    linarith [hbound x]
  have hsN : s x ≤ N := by exact_mod_cast hle
  have he : c n x = s x := min_eq_left (hsN.trans hn)
  exact ⟨congrArg (fun k => W k t (x - a k)) he,
    congrArg (fun k => q k t (x - a k)) he⟩

/-- Countably many compactly supported solutions, with common bounds on bounded time intervals and
common bounds of the initial derivatives, are placed at centres on a ray so far from each other that
the supports are disjoint. The sum is a smooth solution with canonical pressure. -/
theorem exists_superposition {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) {W : ℕ → ℝ → Plane → Plane}
    {q φ : ℕ → ℝ → Plane → ℝ} (h : ∀ k, CompactEuler (r k) (W k) (q k) (φ k))
    (hb : ∀ T : ℝ, ∃ M : ℝ, ∀ k, ∀ t ∈ Icc 0 T, ∀ x,
      ‖W k t x‖ ≤ M ∧ ‖fderiv ℝ (W k t) x‖ ≤ M)
    (hd : ∀ m : ℕ, ∃ C : ℝ, ∀ k x, ‖iteratedFDeriv ℝ m (W k 0) x‖ ≤ C) :
    ∃ (a : ℕ → Plane) (u : ℝ → Plane → Plane) (p : ℝ → Plane → ℝ),
      IsSmoothEulerSolution u p ∧ (∀ t, 0 ≤ t → IsCanonicalPressure (u t) (p t)) ∧
      (∀ T : ℝ, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M ∧ ‖fderiv ℝ (u t) x‖ ≤ M) ∧
      SmoothWithBoundedDerivatives (u 0) ∧
      (∀ k t x, ‖x‖ ≤ r k → u t (x + a k) = W k t x) ∧
      (∀ t x, u t x = 0 ∨ ∃ k, u t x = W k t (x - a k)) := by
  obtain ⟨a, ha, hsep⟩ := superposition_centres hr
  obtain ⟨s, hbound, hdisc, hs⟩ := superposition_selector ha hsep
  let u : ℝ → Plane → Plane := fun t x => W (s x) t (x - a (s x))
  let p : ℝ → Plane → ℝ := fun t x => q (s x) t (x - a (s x))
  have hu : IsSmoothEulerSolution u p := (superposition_solution h hs).1
  have hW : ∀ k t y, r k < ‖y‖ → W k t y = 0 :=
    fun k t y hy => ((h k).support t y hy).1
  refine ⟨a, u, p, hu, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨M, hM⟩ := hb t
    have hMt : ∀ k x, ‖W k t x‖ ≤ M :=
      fun k x => (hM k t ⟨ht, le_rfl⟩ x).1
    exact superposition_pressure hr h hs hbound t hMt
  · intro T
    obtain ⟨M, hM⟩ := hb T
    refine ⟨M, fun t ht x => ?_⟩
    have he : fderiv ℝ (u t) x = fderiv ℝ (W (s x) t) (x - a (s x)) :=
      superposition_fderiv hs hW t x
    rw [he]
    exact hM (s x) t ht (x - a (s x))
  · refine ⟨contDiff_slice hu.smooth_velocity 0, fun m => ?_⟩
    obtain ⟨C, hC⟩ := hd m
    refine ⟨C, fun x => ?_⟩
    have he : iteratedFDeriv ℝ m (u 0) x =
        iteratedFDeriv ℝ m (W (s x) 0) (x - a (s x)) :=
      superposition_iteratedFDeriv hs hW m 0 x
    rw [he]
    exact hC (s x) (x - a (s x))
  · intro k t x hx
    have he : s (x + a k) = k := hdisc (x + a k) k (by
      rw [add_sub_cancel_right]
      exact hx)
    change W (s (x + a k)) t (x + a k - a (s (x + a k))) = W k t x
    rw [he, add_sub_cancel_right]
  · intro t x
    exact Or.inr ⟨s x, rfl⟩

end NestedVortices
