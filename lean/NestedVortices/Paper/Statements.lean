-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Assembly

/-!
# The numbered results of the paper

"Unforced 2D Flows Can Start Bounded and Speed Up Without Limit: Navier--Stokes over Time, Euler
Instantly". The numbers are those of version 1.

The results for the Euler equations (Theorem 1.1 for `ν = 0`, Corollary 1.2, Theorem 1.3 for
`ν = 0`, Theorem 1.4 and Proposition 4.2) are proved without any published theorem as a hypothesis.
The results for `ν > 0` take published theorems as hypotheses, which stand at the end of
`NestedVortices.Defs`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- **Theorem 1.1** for every `ν ≥ 0`. The initial velocity has infinite energy. The hypotheses are
the published theorems `GlobalMildSolutions`, `LinearVelocityBound`, `SmoothMildSolutions` and
`VorticityMaximumPrinciple`, which are used for `ν > 0`. -/
theorem theorem_1_1 (hG : GlobalMildSolutions) (hB : LinearVelocityBound)
    (hS : SmoothMildSolutions) (hP : VorticityMaximumPrinciple) {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ u₀ : Plane → Plane, SmoothWithBoundedDerivatives u₀ ∧
      (∀ x, divergence u₀ x = 0) ∧ ¬ MemLp u₀ 2 volume ∧
      ∃ u : ℝ → Plane → Plane, IsTheSolution ν u₀ u ∧
        ∀ t, 0 ≤ t → ENNReal.ofReal (c * Real.log (2 + t)) ≤ supNorm (u t) := by
  rcases hν.eq_or_lt with rfl | hν'
  · obtain ⟨c, hc, C, u, p, hs, hE, hsol, -, hu, hb⟩ := main_euler
    exact ⟨c, hc, u 0, hs, hsol.divergence_free 0, hE, u, hu, fun t ht => (hb t ht).1⟩
  · obtain ⟨c, hc, u₀, hs, hdiv, hE, u, hu, hb⟩ := main_viscous hG hB hS hP hν'
    exact ⟨c, hc, u₀, hs, hdiv, hE, u, hu.isTheSolution hG hν', hb⟩

/-- **Theorem 1.1 for the Euler equations**, without hypotheses. The solution is smooth, and the
growth of its maximal speed is exactly logarithmic. -/
theorem theorem_1_1_euler :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ (u : ℝ → Plane → Plane) (p : ℝ → Plane → ℝ),
      SmoothWithBoundedDerivatives (u 0) ∧ ¬ MemLp (u 0) 2 volume ∧ IsSmoothEulerSolution u p ∧
      (∀ t, 0 ≤ t → IsCanonicalPressure (u t) (p t)) ∧ IsTheSolution 0 (u 0) u ∧
      ∀ t, 0 ≤ t → ENNReal.ofReal (c * Real.log (2 + t)) ≤ supNorm (u t) ∧
        supNorm (u t) ≤ ENNReal.ofReal (C * Real.log (2 + t)) :=
  main_euler

/-- **Corollary 1.2** for every `ε > 0`, without other hypotheses. -/
theorem corollary_1_2 {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : Plane → Plane, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧ (∀ x, divergence u₀ x = 0) ∧
      supNorm u₀ ≤ ENNReal.ofReal ε ∧
      ∃ (u : ℝ → Plane → Plane) (p : ℝ → Plane → ℝ), IsSmoothEulerSolution u p ∧ u 0 = u₀ ∧
        IsTheSolution 0 u₀ u ∧ ∃ t ∈ Ioo 0 ε, ENNReal.ofReal ε⁻¹ ≤ supNorm (u t) := by
  obtain ⟨r, u, p, χ, h, h0, t, ht, hu⟩ := inflation_euler hε
  exact ⟨u 0, contDiff_slice h.solution.smooth_velocity 0,
    hasCompactSupport_of_norm fun x hx => (h.support 0 x hx).1, h.solution.divergence_free 0, h0,
    u, p, h.solution, rfl, h.isTheSolution, t, ht, hu⟩

/-- **Theorem 1.3** for every `K ≥ 1` and every `ν ≥ 0`. The inequality (1.3) with the constant `K`
fails at the time `T` for every radius `0 < R ≤ cT`. The bounds `B m` of the initial derivatives do
not depend on `T`. The hypotheses are the published theorems `GlobalMildSolutions`,
`SmoothMildSolutions` and `VorticityMaximumPrinciple`, which are used for `ν > 0`. -/
theorem theorem_1_3 (hG : GlobalMildSolutions) (hS : SmoothMildSolutions)
    (hP : VorticityMaximumPrinciple) {K : ℝ} (hK : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 ≤ ν → ∃ (T₀ : ℝ) (B : ℕ → ℝ), ∀ T : ℝ, T₀ ≤ T →
      ∃ u₀ : Plane → Plane, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        (∀ x, divergence u₀ x = 0) ∧
        ENNReal.ofReal (3 / 8) ≤ supNorm u₀ ∧ supNorm u₀ ≤ 1 ∧
        (∀ m x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ B m) ∧
        (ν = 0 → ∃ x, 1 / 200 ≤ |vorticity u₀ x|) ∧
        ∃ u : ℝ → Plane → Plane, IsTheSolution ν u₀ u ∧
          ∀ R : ℝ, 0 < R → R ≤ c * T →
            ¬ ∀ x, (Real.pi * R ^ 2)⁻¹ * ∫ y in Metric.closedBall x R, ‖u T y‖ ^ 2
              ≤ K * (supNorm u₀).toReal ^ 2 := by
  obtain ⟨d, hd⟩ := exists_level_gap K
  refine ⟨_, level_constant_pos d, fun ν hν => ?_⟩
  rcases hν.eq_or_lt with rfl | hν'
  · obtain ⟨T₀, B, h⟩ := discs_euler hK hd
    refine ⟨T₀, B, fun T hT => ?_⟩
    obtain ⟨r, u, p, χ, hE, h1, h2, h3, h4, h5⟩ := h T hT
    exact ⟨u 0, contDiff_slice hE.solution.smooth_velocity 0,
      hasCompactSupport_of_norm fun x hx => (hE.support 0 x hx).1, hE.solution.divergence_free 0,
      h1, h2, h3, fun _ => h4, u, hE.isTheSolution,
      fun R hR hRT => not_mean_energy_le hK h2 (h5 R hR hRT)⟩
  · obtain ⟨T₀, B, h⟩ := discs_viscous hG hS hP hK hd hν'
    refine ⟨T₀, B, fun T hT => ?_⟩
    obtain ⟨u₀, h0, hc, hdiv, h1, h2, h3, u, hu, h5⟩ := h T hT
    exact ⟨u₀, h0, hc, hdiv, h1, h2, h3, fun h => absurd h hν'.ne', u, hu.isTheSolution hG hν',
      fun R hR hRT => not_mean_energy_le hK h2 (h5 R hR hRT)⟩

/-- **Theorem 1.3 for the Euler equations**, for every `K ≥ 1`, without other hypotheses. -/
theorem theorem_1_3_euler {K : ℝ} (hK : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∃ (T₀ : ℝ) (B : ℕ → ℝ), ∀ T : ℝ, T₀ ≤ T →
      ∃ u₀ : Plane → Plane, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        (∀ x, divergence u₀ x = 0) ∧
        ENNReal.ofReal (3 / 8) ≤ supNorm u₀ ∧ supNorm u₀ ≤ 1 ∧
        (∀ m x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ B m) ∧
        (∃ x, 1 / 200 ≤ |vorticity u₀ x|) ∧
        ∃ u : ℝ → Plane → Plane, IsTheSolution 0 u₀ u ∧
          ∀ R : ℝ, 0 < R → R ≤ c * T →
            ¬ ∀ x, (Real.pi * R ^ 2)⁻¹ * ∫ y in Metric.closedBall x R, ‖u T y‖ ^ 2
              ≤ K * (supNorm u₀).toReal ^ 2 := by
  obtain ⟨d, hd⟩ := exists_level_gap K
  obtain ⟨T₀, B, h⟩ := discs_euler hK hd
  refine ⟨_, level_constant_pos d, T₀, B, fun T hT => ?_⟩
  obtain ⟨r, u, p, χ, hE, h1, h2, h3, h4, h5⟩ := h T hT
  exact ⟨u 0, contDiff_slice hE.solution.smooth_velocity 0,
    hasCompactSupport_of_norm fun x hx => (hE.support 0 x hx).1, hE.solution.divergence_free 0,
    h1, h2, h3, h4, u, hE.isTheSolution, fun R hR hRT => not_mean_energy_le hK h2 (h5 R hR hRT)⟩

/-- **Theorem 1.4**, without hypotheses. The last conjunct is the first sentence of the paragraph
"Smooth solutions" after the theorem. The fields `u` and `v J` vanish outside one fixed disc. -/
theorem theorem_1_4 :
    ∃ (u₀ : Plane → Plane) (u : ℝ → Plane → Plane) (Y : ℝ → Plane)
      (v : ℕ → ℝ → Plane → Plane) (p : ℕ → ℝ → Plane → ℝ) (ρ : ℝ),
      Continuous u₀ ∧ HasCompactSupport u₀ ∧ WeaklyDivergenceFree u₀ ∧
      IsWeakEulerSolution u₀ u ∧ (∀ t x, ρ < ‖x‖ → u t x = 0) ∧
      -- (1)
      Continuous Y ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Plane => u z.1 z.2) {z | z.2 ≠ Y z.1} ∧
      (∀ t, 0 ≤ t → 1 / 2 * ∫ x, ‖u t x‖ ^ 2 = 1 / 2 * ∫ x, ‖u₀ x‖ ^ 2) ∧
      (∃ w : ℝ → Plane → ℝ, (∀ t, 0 ≤ t → HasWeakVorticity (u t) (w t)) ∧
        ∀ q : ℝ, 1 ≤ q → q < 2 → ∃ C : ℝ, ∀ t, 0 ≤ t →
          eLpNorm (w t) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C) ∧
      -- (2)
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ r : ℝ, 0 < r →
        eLpNorm (u t) ⊤ (volume.restrict (Metric.ball (Y t) r)) = ⊤) ∧
      -- (3)
      (∀ J, 1 ≤ J → IsSmoothEulerSolution (v J) (p J) ∧ ∀ t x, ρ < ‖x‖ → v J t x = 0) ∧
      TendstoUniformly (fun J => v J 0) u₀ atTop ∧
      Tendsto (fun J => ⨆ t : Ici (0 : ℝ), eLpNorm (fun x => v J t x - u t x) 2 volume)
        atTop (𝓝 0) ∧
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        Tendsto (fun J => supNorm (v J t)) atTop (𝓝 ⊤) := by
  obtain ⟨g⟩ := exists_cutoff
  obtain ⟨u₀, p, h1, h2, h3, h4, h5, h6, h7⟩ := exists_loss_of_continuity g
  obtain ⟨w, hw1, hw2⟩ := limitField_vorticity g
  refine ⟨u₀, limitField g, limitCentre, approxField g, p, 2 * lam 1, h1, h2, h3, h4,
    fun t x hx => limitField_support g hx,
    continuous_limitCentre, limitField_smooth g, h5, ⟨w, fun t _ => hw1 t, fun q hq1 hq2 => ?_⟩,
    ae_restrict_of_ae (limitField_unbounded g), h6, h7, ?_,
    ae_restrict_of_ae (approxField_blowup g)⟩
  · obtain ⟨C, hC⟩ := hw2 q hq1 hq2
    exact ⟨C, fun t _ => hC t⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_approxField g)
      (fun _ => bot_le) fun J => iSup_le fun t => le_iSup (fun t : ℝ =>
        eLpNorm (fun x => approxField g J t x - limitField g t x) 2 volume) t

/-- **Proposition 4.2** for every cutoff function `g` of Section 4, without other hypotheses. -/
theorem proposition_4_2 (g : Cutoff) :
    -- (1)
    (∀ J : ℕ, 1 ≤ J → ∃ p : ℝ → Plane → ℝ, IsSmoothEulerSolution (nestedFlow g J) p ∧
      (∀ t, IsCanonicalPressure (nestedFlow g J t) (p t)) ∧
      ∀ t x, 2 * 9 ^ J < ‖x‖ → nestedFlow g J t x = 0 ∧ p t x = 0) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ (J : ℕ) (t : ℝ) (x : Plane),
      ‖iteratedFDeriv ℝ m (nestedFlow g J t) x‖ ≤ C) ∧
    -- (2)
    (∀ (J : ℕ) (t : ℝ), 0 ≤ t → ∀ x, ‖nestedFlow g J t x‖ ≤
      27 / 8 + 9 / 8 * ∑ i ∈ Finset.Icc 1 J, min 2 (angularSpeed J i * t)) ∧
    (∀ J : ℕ, supNorm (nestedFlow g J 0) < 4) ∧
    (∃ C : ℝ, ∀ (J : ℕ) (t : ℝ), 0 ≤ t → ∀ x, ‖nestedFlow g J t x‖ ≤ C * Real.log (2 + t)) ∧
    -- (3)
    (∀ J : ℕ, (J : ℝ) ≤ ‖nestedFlow g J (alignTime J) (centre J 0 (alignTime J))‖) ∧
    (∀ (J : ℕ) (t : ℝ), |t - alignTime J| ≤ 1 →
      1 / 2 * (J : ℝ) ≤ ‖nestedFlow g J t (centre J 0 t)‖) := by
  refine ⟨fun J hJ => ?_, fun m hm => ?_, fun J t ht x => norm_nestedFlow_le g J ht x, fun J => ?_,
    ?_, le_norm_nestedFlow_alignTime g, fun J t ht => ?_⟩
  · obtain ⟨p, χ, h⟩ := nestedFlow_compactEuler g hJ
    exact ⟨p, h.solution, h.isCanonicalPressure,
      fun t x hx => ⟨(h.support t x hx).1, (h.support t x hx).2.1⟩⟩
  · obtain ⟨C, -, hC⟩ := exists_iteratedFDeriv_nestedFlow_le g hm
    exact ⟨C, hC⟩
  · refine (supNorm_le_ofReal (contDiff_nestedFlow g J 0).continuous (M := 27 / 8)
      fun x => ?_).trans_lt ?_
    · simpa using norm_nestedFlow_le g J le_rfl x
    · rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  · obtain ⟨C, -, hC⟩ := exists_norm_nestedFlow_le_log
    exact ⟨C, hC g⟩
  · linarith [le_norm_nestedFlow_near g J ht]

/-- **Proposition 5.1** for every cutoff function `g` of Section 4. The hypotheses are the published
theorems `GlobalMildSolutions`, `SmoothMildSolutions` and `VorticityMaximumPrinciple`. -/
theorem proposition_5_1 (g : Cutoff) (hG : GlobalMildSolutions)
    (hS : SmoothMildSolutions) (hP : VorticityMaximumPrinciple) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ J : ℕ in atTop, ∀ ν : ℝ, 0 < ν → ν ≤ δ / alignTime J ^ 2 →
      ∃ u : ℝ → Plane → Plane, IsTheSolution ν (nestedFlow g J 0) u ∧
        ∀ t ∈ Icc (alignTime J) (alignTime J + 1),
          1 / 3 * (J : ℝ) ≤ ‖u t (centre J 0 t)‖ := by
  obtain ⟨δ, hδ, ε, hε, h⟩ := viscous_closeness g hG hS hP
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, hε.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 6),
    eventually_ge_atTop 1] with J hJ hεJ hJ1 ν hν hνδ
  obtain ⟨u, hu, -⟩ := hG ν hν _ (nestedFlow_isBUC g J 0)
  refine ⟨u, hu.isTheSolution hG hν, fun t ht => ?_⟩
  have hT : 0 < alignTime J := mul_pos Real.pi_pos (by positivity)
  have h1 := hJ ν hν hνδ u hu t ⟨by linarith [ht.1], ht.2⟩ (centre J 0 t)
  have h2 := le_norm_nestedFlow_near g J (t := t)
    (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h3 := norm_sub_norm_le (nestedFlow g J t (centre J 0 t)) (u t (centre J 0 t))
  rw [norm_sub_rev] at h3
  have h4 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  linarith

end NestedVortices
