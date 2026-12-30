-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.ZeroFlow
public import NestedVortices.ZeroRegular
public import NestedVortices.Lacunary

/-!
# Theorem 1.4: instantaneous loss of continuity
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

lemma tendsto_lam : Tendsto lam atTop (𝓝 0) := by
  have : lam = fun m : ℕ => (1 / 9 : ℝ) ^ m := by funext m; unfold lam; rw [one_div, inv_pow]
  rw [this]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- A point other than `Y_∞(t)` is outside the discs of all small levels. -/
lemma eventually_outside {t : ℝ} {x : Plane} (hx : x ≠ limitCentre t) :
    ∀ᶠ n : ℕ in atTop, 2 * lam n < ‖x - zeroCentre n t‖ := by
  have h0 : 0 < ‖x - limitCentre t‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have h1 : Tendsto (fun n => 25 / 8 * lam n) atTop (𝓝 0) := by simpa using tendsto_lam.const_mul _
  filter_upwards [h1.eventually_lt_const h0, eventually_ge_atTop 1] with n hn hn1
  have h2 := norm_limitCentre_sub_le hn1 t
  have h3 : ‖x - limitCentre t‖ ≤ ‖x - zeroCentre n t‖ + ‖limitCentre t - zeroCentre n t‖ := by
    rw [show x - limitCentre t = (x - zeroCentre n t) - (limitCentre t - zeroCentre n t) by abel]
    exact norm_sub_le _ _
  linarith

/-- A point of the disc of level `k` other than `Y_∞(t)` lies in exactly one shell. -/
lemma exists_shell {k : ℕ} {t : ℝ} {x : Plane} (hx : x ≠ limitCentre t)
    (hk : ‖x - zeroCentre k t‖ ≤ 2 * lam k) : ∃ m, k ≤ m ∧ ‖x - zeroCentre m t‖ ≤ 2 * lam m ∧
      2 * lam (m + 1) < ‖x - zeroCentre (m + 1) t‖ := by
  classical
  have hex : ∃ n, k ≤ n ∧ 2 * lam n < ‖x - zeroCentre n t‖ := by
    obtain ⟨n, hn, hn'⟩ := ((eventually_outside hx).and (eventually_ge_atTop k)).exists
    exact ⟨n, hn', hn⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hne : Nat.find hex ≠ k := fun h => by rw [h] at h2; linarith
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · have h3 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    by_contra hcon
    exact h3 ⟨by omega, not_le.1 hcon⟩
  · rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact h2

/-- The initial field with its limit value at `Y_∞(0)`. -/
theorem exists_continuous_initial (g : Cutoff) :
    ∃ u₀ : Plane → Plane, Continuous u₀ ∧ (∀ x, x ≠ limitCentre 0 → u₀ x = limitField g 0 x) ∧
      TendstoUniformly (fun J : ℕ => approxField g J 0) u₀ atTop := by
  classical
  obtain ⟨S, hS⟩ := exists_tendsto_alternating
  set Sv : Plane := S • perp (unitVec 0) with hSv
  have hpv : ∀ n, partialVelocity n 0
      = (∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * coeff m) • perp (unitVec 0) := by
    intro n
    unfold partialVelocity
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : unitVec (phase k 0) = (-1 : ℝ) ^ k • unitVec 0 := by
      ext i; fin_cases i <;> simp [phase, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    rw [this, perp_smul, smul_smul, mul_comm]
  have hlim : Tendsto (fun n => ‖partialVelocity n 0 - Sv‖) atTop (𝓝 0) := by
    simp_rw [hpv, hSv, ← sub_smul, norm_smul, norm_perp, norm_unitVec, mul_one]
    simpa using (hS.sub_const S).norm
  set u₀ : Plane → Plane := fun x => if x = limitCentre 0 then Sv else limitField g 0 x with hu
  have hunif : TendstoUniformly (fun J : ℕ => approxField g J 0) u₀ atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlim.eventually_lt_const (by positivity : 0 < ε / 8)).and
      (tendsto_coeff.eventually_lt_const (by positivity : 0 < ε / 16)))
    filter_upwards [eventually_ge_atTop (N + 1)] with J hJ x
    rw [dist_eq_norm]
    have hshell : ∀ (w : Plane) (m : ℕ), N + 1 ≤ m → ‖w - partialVelocity (m - 1) 0‖ ≤ 2 * coeff m →
        ‖w - Sv‖ < ε / 4 := by
      intro w m hm hw
      have h1 := (hN (m - 1) (by omega)).1
      have h2 := (hN m (by omega)).2
      calc ‖w - Sv‖ = ‖(w - partialVelocity (m - 1) 0) + (partialVelocity (m - 1) 0 - Sv)‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ < ε / 4 := by linarith
    rcases lt_or_ge (2 * lam (J + 1)) ‖x - zeroCentre (J + 1) 0‖ with hx | hx
    · have hne : x ≠ limitCentre 0 := by
        rintro rfl
        have := norm_limitCentre_sub_le (m := J + 1) (by omega) 0
        linarith [lam_pos (J + 1)]
      rw [hu]; simp only [hne, if_false]
      rw [limitField_eq_approxField g hx, sub_self, norm_zero]; exact hε
    · have h1 : ‖approxField g J 0 x - Sv‖ < ε / 4 := by
        refine hshell _ J (by omega) (approxField_shell g (by omega) le_rfl ?_ fun h => absurd h
          (lt_irrefl _))
        exact (zero_core (by omega) (Nat.lt_succ_self J) hx).trans (by linarith [lam_pos J])
      have h2 : ‖u₀ x - Sv‖ < ε / 4 := by
        by_cases hne : x = limitCentre 0
        · rw [hu]; simp only [hne, if_true]; rw [sub_self, norm_zero]; positivity
        · obtain ⟨m, hm, hm1, hm2⟩ := exists_shell hne hx
          rw [hu]; simp only [hne, if_false]
          exact hshell _ m (by omega) (limitField_shell g (by omega) hm1 hm2)
      calc ‖u₀ x - approxField g J 0 x‖ = ‖(u₀ x - Sv) - (approxField g J 0 x - Sv)‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ < ε := by linarith
  refine ⟨u₀, ?_, fun x hx => by rw [hu]; simp [hx], hunif⟩
  exact hunif.continuous (Frequently.of_forall fun J => (contDiff_approxField g J 0).continuous)

/-- The plane as the complex plane. -/
def toC (v : Plane) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

lemma norm_toC (v : Plane) : ‖toC v‖ = ‖v‖ := by
  have h : ‖toC v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]; simp [toC]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma toC_partialVelocity (n : ℕ) (t : ℝ) : toC (partialVelocity n t)
    = Complex.I * ∑ k ∈ Finset.range n, (coeff (k + 1) : ℂ)
      * Complex.exp (((((k + 1 : ℕ) : ℝ) * Real.pi + totalSpeed (k + 1) * t : ℝ) : ℂ)
        * Complex.I) := by
  induction n with
  | zero => simp [partialVelocity, toC]
  | succ n ih =>
    have h1 : partialVelocity (n + 1) t
        = partialVelocity n t + coeff (n + 1) • perp (unitVec (phase (n + 1) t)) := by
      unfold partialVelocity; rw [Finset.sum_Icc_succ_top (by omega)]
    have h2 : toC (partialVelocity (n + 1) t)
        = toC (partialVelocity n t) + coeff (n + 1) * (Complex.I
          * Complex.exp ((phase (n + 1) t : ℂ) * Complex.I)) := by
      rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [toC, PiLp.add_apply, PiLp.smul_apply, perp_apply_zero, perp_apply_one,
        unitVec_apply_zero, unitVec_apply_one, smul_eq_mul]
      push_cast
      linear_combination (-(coeff (n + 1) : ℂ) * Complex.sin (phase (n + 1) t : ℂ)) * Complex.I_sq
    rw [h2, ih, Finset.sum_range_succ, mul_add]
    congr 1
    unfold phase; ring

/-- The partial sums `S_n(t)` are unbounded for almost every `t`. -/
theorem partialVelocity_unbounded :
    ∀ᵐ t : ℝ, ¬ BddAbove (range fun n : ℕ => ‖partialVelocity n t‖) := by
  have h0 : 0 < totalSpeed (0 + 1) := by
    have h1 : 0 < amp 1 := by simp [amp]
    have h2 := amp_le_coeff (m := 1) le_rfl
    have h3 : 0 < coeff 1 := h1.trans_le h2
    rcases (totalSpeed_nonneg 1).eq_or_lt with h | h
    · rw [coeff, ← h, mul_zero] at h3; exact absurd h3 (lt_irrefl _)
    · exact h
  have h := lacunary_unbounded (Γ := fun k => totalSpeed (k + 1))
    (φ := fun k => ((k + 1 : ℕ) : ℝ) * Real.pi) (b := fun k => coeff (k + 1)) h0
    (fun k => six_mul_totalSpeed_le (by omega)) (fun k => coeff_nonneg _) not_summable_coeff_sq
  filter_upwards [h] with t ht
  convert ht using 4 with n
  rw [← norm_toC, toC_partialVelocity, norm_mul, Complex.norm_I, one_mul]

/-- An unbounded sequence is unbounded along every tail. -/
lemma exists_large_of_unbounded {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (h : ¬ BddAbove (range f)) (N : ℕ)
    (K : ℝ) : ∃ n, N ≤ n ∧ K < f n := by
  by_contra hcon
  push Not at hcon
  refine h ⟨max K (∑ i ∈ Finset.range N, f i), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases le_or_gt N n with hn | hn
  · exact (hcon n hn).trans (le_max_left _ _)
  · exact (Finset.single_le_sum (f := f) (fun i _ => hf i) (Finset.mem_range.2 hn)).trans
      (le_max_right _ _)

/-- For almost every `t` the limit field is essentially unbounded near `Y_∞(t)`. -/
theorem limitField_unbounded (g : Cutoff) :
    ∀ᵐ t : ℝ, ∀ r : ℝ, 0 < r →
      eLpNorm (limitField g t) ⊤ (volume.restrict (Metric.ball (limitCentre t) r)) = ⊤ := by
  filter_upwards [partialVelocity_unbounded] with t ht r hr
  have hmeas : AEStronglyMeasurable (limitField g t)
      (volume.restrict (Metric.ball (limitCentre t) r)) :=
    (aestronglyMeasurable_limitField g t).restrict
  rw [eLpNorm_exponent_top hmeas]
  by_contra hfin
  set L : ℝ := (eLpNormEssSup (limitField g t)
    (volume.restrict (Metric.ball (limitCentre t) r))).toReal with hL
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_lam.eventually_lt_const
    (by positivity : 0 < r / 2)).and (tendsto_coeff.eventually_lt_const one_pos)).and
      (eventually_ge_atTop 1))
  obtain ⟨n, hn, hnK⟩ := exists_large_of_unbounded (fun n => norm_nonneg _) ht N (L + 2)
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN (n + 1) (by omega)
  -- on the disc of radius `λ_m/2` about `Y_m` the speed is larger than `L`
  have hbig : ∀ x ∈ Metric.ball (zeroCentre (n + 1) t) (1 / 2 * lam (n + 1)),
      L < ‖limitField g t x‖ := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h4 := limitField_shell g h3 (hx.le.trans (by linarith [lam_pos (n + 1)]))
      (half_disc_outside h3 hx.le)
    rw [Nat.add_sub_cancel] at h4
    have h5 := norm_sub_norm_le (partialVelocity n t) (limitField g t x)
    rw [norm_sub_rev] at h5
    linarith
  have hsub : Metric.ball (zeroCentre (n + 1) t) (1 / 2 * lam (n + 1))
      ⊆ Metric.ball (limitCentre t) r := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have h4 := norm_limitCentre_sub_le h3 t
    calc ‖x - limitCentre t‖ = ‖(x - zeroCentre (n + 1) t)
          - (limitCentre t - zeroCentre (n + 1) t)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ < r := by linarith [lam_pos (n + 1)]
  have hae := ae_le_eLpNormEssSup (f := limitField g t)
    (μ := volume.restrict (Metric.ball (limitCentre t) r))
  have hnull : volume (Metric.ball (zeroCentre (n + 1) t) (1 / 2 * lam (n + 1))) = 0 := by
    rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hae
    refine measure_mono_null (fun x hx => ?_) hae
    simp only [mem_setOf_eq, Classical.not_imp, not_le]
    refine ⟨hsub hx, ?_⟩
    rw [← ENNReal.ofReal_toReal hfin, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt (hbig x hx))).2 (hbig x hx)
  exact (Metric.measure_ball_pos volume _ (by linarith [lam_pos (n + 1)])).ne' hnull

/-- For almost every `t` the maximal speed of the smooth approximations tends to infinity. -/
theorem approxField_blowup (g : Cutoff) :
    ∀ᵐ t : ℝ, Tendsto (fun J : ℕ => supNorm (approxField g J t)) atTop (𝓝 ⊤) := by
  filter_upwards [partialVelocity_unbounded] with t ht
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro K
  obtain ⟨n, -, hn⟩ := exists_large_of_unbounded (fun n => norm_nonneg _) ht 0 K
  filter_upwards [eventually_ge_atTop (n + 1)] with J hJ
  have h1 := ofReal_norm_le_supNorm (contDiff_approxField g J t).continuous (zeroCentre (n + 1) t)
  rw [approxField_centre g (by omega) hJ, Nat.add_sub_cancel] at h1
  refine lt_of_lt_of_le ?_ h1
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (K.2.trans_lt hn)).2 hn

end NestedVortices
