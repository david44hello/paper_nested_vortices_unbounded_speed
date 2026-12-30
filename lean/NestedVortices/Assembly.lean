-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.EulerMain
public import NestedVortices.ZeroMain
public import NestedVortices.ViscousMain
public import NestedVortices.ViscousDiscs

/-!
# From the pieces to the numbered results
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- For positive viscosity a mild solution is the solution. -/
theorem IsMildSolution.isTheSolution (hG : GlobalMildSolutions) {ν : ℝ} (hν : 0 < ν)
    {u₀ : Plane → Plane} {u : ℝ → Plane → Plane} (h : IsMildSolution ν u₀ u) :
    IsTheSolution ν u₀ u := by
  have h0 : IsBUCDivergenceFree u₀ := by
    have := h.mem_space 0 le_rfl
    rwa [h.initial] at this
  refine ⟨Or.inl ⟨hν, h⟩, h.initial, h.continuousOn, fun v hv => ?_⟩
  rcases hv with ⟨-, hv⟩ | ⟨h1, -⟩
  · obtain ⟨w, -, hw⟩ := hG ν hν u₀ h0
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    rw [hw v hv t (le_of_lt ht), hw u h t (le_of_lt ht)]
  · exact absurd h1 hν.ne'

/-- The conclusion of Theorem 1.3 from a large mean energy on one disc. -/
lemma not_mean_energy_le {K : ℝ} (hK : 1 ≤ K) {u₀ : Plane → Plane} (hu₀ : supNorm u₀ ≤ 1)
    {v : Plane → Plane} {R : ℝ}
    (h : ∃ x, K < (Real.pi * R ^ 2)⁻¹ * ∫ y in Metric.closedBall x R, ‖v y‖ ^ 2) :
    ¬ ∀ x, (Real.pi * R ^ 2)⁻¹ * ∫ y in Metric.closedBall x R, ‖v y‖ ^ 2
      ≤ K * (supNorm u₀).toReal ^ 2 := by
  intro hall
  obtain ⟨x, hx⟩ := h
  have h1 : (supNorm u₀).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu₀
  have h2 : (supNorm u₀).toReal ^ 2 ≤ 1 := pow_le_one₀ ENNReal.toReal_nonneg h1
  nlinarith [hall x]

/-- An integer `d` as in the proof of Theorem 1.3. -/
lemma exists_level_gap (K : ℝ) : ∃ d : ℕ, 13 / 4 + 4 * Real.sqrt K < d := exists_nat_gt _

lemma level_constant_pos (d : ℕ) : 0 < ((9 : ℝ) ^ d)⁻¹ / (8 * Real.pi) := by
  have := Real.pi_pos; positivity

/-! ### Theorem 1.4 from its parts -/

lemma norm_limitCentre_le (t : ℝ) : ‖limitCentre t‖ ≤ 9 / 8 * lam 1 := by
  simpa [zeroCentre] using norm_limitCentre_sub_le (m := 1) le_rfl t

theorem exists_loss_of_continuity (g : Cutoff) :
    ∃ (u₀ : Plane → Plane) (p : ℕ → ℝ → Plane → ℝ),
      Continuous u₀ ∧ HasCompactSupport u₀ ∧ WeaklyDivergenceFree u₀ ∧
      IsWeakEulerSolution u₀ (limitField g) ∧
      (∀ t, 0 ≤ t → 1 / 2 * ∫ x, ‖limitField g t x‖ ^ 2 = 1 / 2 * ∫ x, ‖u₀ x‖ ^ 2) ∧
      (∀ J, 1 ≤ J → IsSmoothEulerSolution (approxField g J) (p J) ∧
        ∀ t x, 2 * lam 1 < ‖x‖ → approxField g J t x = 0) ∧
      TendstoUniformly (fun J => approxField g J 0) u₀ atTop := by
  classical
  obtain ⟨u₀, hc, heq, hunif⟩ := exists_continuous_initial g
  have hae : u₀ =ᵐ[volume] limitField g 0 := by
    filter_upwards [ae_ne_limitCentre 0] with x hx using heq x hx
  have hw := limitField_isWeakEulerSolution g
  choose p χ hp using fun J : ℕ => fun hJ : 1 ≤ J => approxField_compactEuler g hJ
  refine ⟨u₀, fun J => if hJ : 1 ≤ J then p J hJ else fun _ _ => 0, hc, ?_, ?_, ?_, ?_, ?_, hunif⟩
  · refine hasCompactSupport_of_norm (r := 2 * lam 1) fun x hx => ?_
    have hne : x ≠ limitCentre 0 := by
      rintro rfl; linarith [norm_limitCentre_le 0, lam_pos 1]
    rw [heq x hne]; exact limitField_support g hx
  · intro φ hφ hφc
    have h0 := hw.divergence_free 0 le_rfl φ hφ hφc
    rw [← h0]
    refine integral_congr_ae (f := fun x => fderiv ℝ φ x (u₀ x))
      (g := fun x => fderiv ℝ φ x (limitField g 0 x)) ?_
    filter_upwards [hae] with x hx
    rw [hx]
  · refine ⟨hw.measurable, hw.memLp, hw.continuous, hw.divergence_free, hae.symm,
      fun ψ hψ hψc hdiv => ?_⟩
    have h0 : ∫ x, ⟪u₀ x, ψ (0, x)⟫_ℝ = ∫ x, ⟪limitField g 0 x, ψ (0, x)⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    rw [h0]
    exact hw.equation ψ hψ hψc hdiv
  · intro t _
    have h0 : ∫ x, ‖u₀ x‖ ^ 2 = ∫ x, ‖limitField g 0 x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    rw [h0, limitField_energy g t]
  · intro J hJ
    refine ⟨?_, fun t x hx => approxField_support g J t x hx⟩
    simp only [hJ, dif_pos]
    exact (hp J hJ).solution

end NestedVortices
