-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.ZeroRegular
public import NestedVortices.Nest

/-!
# The limit field is a weak solution with constant energy
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### The approximations are smooth solutions -/

/-- `v^J` is a smooth solution with support in the disc of radius `2 λ_1`. -/
theorem approxField_compactEuler (g : Cutoff) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ p χ : ℝ → Plane → ℝ, CompactEuler (2 * lam 1) (approxField g J) p χ := by
  set ℓ : ℕ → ℝ := fun j => lam (J + 1) * 9 ^ j with hℓ
  set A : ℕ → ℝ := fun j => speed (J + 1 - j) with hA
  set ϑ : ℕ → ℝ := fun j => ((J + 1 - j : ℕ) : ℝ) * Real.pi with hϑ
  have hℓm : ∀ j, j ≤ J → ℓ j = lam (J + 1 - j) := by
    intro j hj
    rw [hℓ]; simp only
    unfold lam
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity), ← div_eq_mul_inv, eq_div_iff (by positivity),
      ← pow_add]
    congr 1; omega
  obtain ⟨p, χ, h⟩ := levelField_compactEuler g (ℓ := ℓ) A ϑ
    (fun j => mul_pos (lam_pos _) (by positivity)) (fun j => by rw [hℓ]; simp only; ring) hJ
  refine ⟨p, χ, ?_⟩
  rw [hℓm J le_rfl, show J + 1 - J = 1 by omega] at h
  have hang : ∀ i, i ≤ J → ∀ t, levelAngle A ϑ J i t = phase (J + 1 - i) t := by
    intro i hi t
    unfold levelAngle phase totalSpeed
    congr 2
    refine Finset.sum_nbij' (fun k => J + 1 - k) (fun k => J + 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro k _; rfl
  have hcen : ∀ j, 1 ≤ j → j ≤ J → ∀ t, levelCentre ℓ A ϑ J j t = zeroCentre (J + 1 - j) t := by
    intro j hj1 hj t
    unfold levelCentre zeroCentre
    refine Finset.sum_nbij' (fun k => J + 1 - k) (fun k => J + 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Ico]; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ioc]; omega
    · intro k hk; rw [Finset.mem_Ioc] at hk; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      rw [hℓm k hk.2, hang k hk.2]
  have hfield : levelField g ℓ A ϑ J = approxField g J := by
    funext t x
    unfold levelField approxField
    refine Finset.sum_nbij' (fun k => J + 1 - k) (fun k => J + 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [hℓm k hk.2, hcen k hk.1 hk.2]; rfl
  rwa [hfield] at h

/-- `v^J → u` in `L²`, uniformly in time. -/
theorem tendsto_approxField (g : Cutoff) :
    Tendsto (fun J : ℕ => ⨆ t : ℝ,
      eLpNorm (fun x => approxField g J t x - limitField g t x) 2 volume) atTop (𝓝 0) := by
  obtain ⟨τ, -, hτ, hτ1, -⟩ := exists_approx_rate g (q := 2) one_le_two
  rw [ENNReal.ofReal_ofNat] at hτ1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hτ) (fun _ => bot_le) fun J => iSup_le fun t => hτ1 J t

theorem limitField_support (g : Cutoff) {t : ℝ} {x : Plane} (hx : 2 * lam 1 < ‖x‖) :
    limitField g t x = 0 := by
  rw [limitField_eq_approxField g (J := 0) (by simpa [zeroCentre] using hx)]
  simp [approxField]

lemma approxField_support (g : Cutoff) (J : ℕ) (t : ℝ) (x : Plane) (hx : 2 * lam 1 < ‖x‖) :
    approxField g J t x = 0 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [approxField]
  · obtain ⟨p, χ, h⟩ := approxField_compactEuler g hJ
    exact (h.support t x hx).1

/-! ### One majorant for all approximations -/

/-- The sum of the absolute values of all levels. -/
def zeroMajorant (g : Cutoff) (t : ℝ) (x : Plane) : ℝ :=
  ∑' m : ℕ, ‖zeroVortex g (m + 1) (x - zeroCentre (m + 1) t)‖

lemma summable_zeroMajorant (g : Cutoff) {t : ℝ} {x : Plane} (hx : x ≠ limitCentre t) :
    Summable fun m : ℕ => ‖zeroVortex g (m + 1) (x - zeroCentre (m + 1) t)‖ := by
  obtain ⟨N, hN⟩ := exists_level_small (norm_pos_iff.2 (sub_ne_zero.2 hx))
  refine summable_of_ne_finset_zero (s := Finset.range N) fun m hm => ?_
  rw [zeroVortex_eq_zero g (by omega) (hN _ (by simp at hm; omega)), norm_zero]

lemma zeroMajorant_nonneg (g : Cutoff) (t : ℝ) (x : Plane) : 0 ≤ zeroMajorant g t x :=
  tsum_nonneg fun _ => norm_nonneg _

lemma norm_approxField_le (g : Cutoff) (J : ℕ) {t : ℝ} {x : Plane} (hx : x ≠ limitCentre t) :
    ‖approxField g J t x‖ ≤ zeroMajorant g t x := by
  rw [approxField_eq_range]
  exact (norm_sum_le _ _).trans ((summable_zeroMajorant g hx).sum_le_tsum _
    fun _ _ => norm_nonneg _)

/-- The curve `Y_∞` is a null set in space-time. -/
lemma ae_prod_ne_limitCentre (μ : Measure ℝ) [SFinite μ] :
    ∀ᵐ z ∂(μ.prod (volume : Measure Plane)), z.2 ≠ limitCentre z.1 := by
  have hcl : IsClosed {z : ℝ × Plane | z.2 = limitCentre z.1} :=
    isClosed_eq continuous_snd (continuous_limitCentre.comp continuous_fst)
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.measure_prod_null hcl.measurableSet]
  refine ae_of_all _ fun t => ?_
  have : Prod.mk t ⁻¹' {z : ℝ × Plane | z.2 = limitCentre z.1} = {limitCentre t} := by
    ext x; simp
  simp only [this, Pi.zero_apply]
  exact measure_singleton _

lemma aestronglyMeasurable_zeroMajorant_joint (g : Cutoff) (μ : Measure ℝ) [SFinite μ] :
    AEStronglyMeasurable (fun z : ℝ × Plane => zeroMajorant g z.1 z.2) (μ.prod volume) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) (z : ℝ × Plane) =>
    ∑ m ∈ Finset.range n, ‖zeroVortex g (m + 1) (z.2 - zeroCentre (m + 1) z.1)‖) (fun n => ?_) ?_
  · exact (continuous_finsetSum _ fun m _ => ((contDiff_zeroVortex g _).continuous.comp
      (continuous_snd.sub ((contDiff_zeroCentre _).continuous.comp
        continuous_fst))).norm).aestronglyMeasurable
  · filter_upwards [ae_prod_ne_limitCentre μ] with z hz
    exact (summable_zeroMajorant g hz).hasSum.tendsto_sum_nat

lemma aestronglyMeasurable_limitField_joint (g : Cutoff) (μ : Measure ℝ) [SFinite μ] :
    AEStronglyMeasurable (fun z : ℝ × Plane => limitField g z.1 z.2) (μ.prod volume) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) (z : ℝ × Plane) => approxField g n z.1 z.2)
    (fun n => (contDiff_approxField_joint g n).continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_prod_ne_limitCentre μ] with z hz using tendsto_approxField_apply g hz

lemma exists_zeroMajorant_le (g : Cutoff) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t,
    Integrable (fun x => zeroMajorant g t x ^ 2) volume ∧ ∫ x, zeroMajorant g t x ^ 2 ≤ K ^ 2 := by
  obtain ⟨a, ha0, ha, hfa⟩ := exists_level_series g (q := 2) one_le_two
  refine ⟨∑' m, a m, tsum_nonneg ha0, fun t => ?_⟩
  have hm : ∀ m : ℕ, AEStronglyMeasurable
      (fun x => ‖zeroVortex g (m + 1) (x - zeroCentre (m + 1) t)‖) volume := fun m =>
    ((contDiff_zeroVortex g _).continuous.comp
      (continuous_id.sub continuous_const)).norm.aestronglyMeasurable
  have hlim : ∀ᵐ x, Tendsto (fun n => ∑ m ∈ Finset.range n,
      ‖zeroVortex g (m + 1) (x - zeroCentre (m + 1) t)‖) atTop (𝓝 (zeroMajorant g t x)) := by
    filter_upwards [ae_ne_limitCentre t] with x hx
    exact (summable_zeroMajorant g hx).hasSum.tendsto_sum_nat
  have h1 := eLpNorm_sum_limit_le (p := 2) one_le_two hm ha0 ha (fun m => by
    have h2 := hfa m t
    rw [ENNReal.ofReal_ofNat] at h2
    have h3 : AEStronglyMeasurable (fun x => zeroVortex g (m + 1) (x - zeroCentre (m + 1) t))
        volume := ((contDiff_zeroVortex g _).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
    rwa [eLpNorm_norm _ h3])
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n => Finset.aestronglyMeasurable_fun_sum _
      fun m _ => hm m) hlim) hlim
  have h2 := integral_norm_sq_le (tsum_nonneg ha0) h1
  simpa [Real.norm_eq_abs, sq_abs] using h2

/-! ### Conservation of energy -/

/-- The energy of a smooth compactly supported solution is constant. -/
theorem CompactEuler.energy {r : ℝ} {W : ℝ → Plane → Plane} {q φ : ℝ → Plane → ℝ}
    (h : CompactEuler r W q φ) (t : ℝ) : ∫ x, ‖W t x‖ ^ 2 = ∫ x, ‖W 0 x‖ ^ 2 := by
  have hG : ContDiff ℝ ∞ fun z : ℝ × Plane => ⟪W z.1 z.2, W z.1 z.2⟫_ℝ :=
    h.solution.smooth_velocity.inner ℝ h.solution.smooth_velocity
  have hd : ∀ s, HasDerivAt (fun s => ∫ x, ⟪W s x, W s x⟫_ℝ) 0 s := by
    intro s
    have h1 := hasDerivAt_integral_slice hG (r := r)
      (fun s x hx => by simp [(h.support s x hx).1]) s
    have hW : ContDiff ℝ ∞ (W s) := contDiff_slice h.solution.smooth_velocity s
    have hq : ContDiff ℝ ∞ (q s) := contDiff_slice h.solution.smooth_pressure s
    have hc : HasCompactSupport (W s) := hasCompactSupport_of_norm fun x hx => (h.support s x hx).1
    have h2 := integral_inner_transport hW hW (h.solution.divergence_free s) (Or.inl hc)
    have h3 := integral_gradient_inner hq hW (Or.inr hc)
    have cT : Continuous fun x => ⟪fderiv ℝ (W s) x (W s x), W s x⟫_ℝ
        + ⟪W s x, fderiv ℝ (W s) x (W s x)⟫_ℝ := by
      have c1 : Continuous fun x => fderiv ℝ (W s) x (W s x) :=
        (hW.continuous_fderiv (by simp)).clm_apply hW.continuous
      exact (c1.inner hW.continuous).add (hW.continuous.inner c1)
    have cP : Continuous fun x => ⟪gradient (q s) x, W s x⟫_ℝ + q s x * divergence (W s) x :=
      ((contDiff_gradient hq).continuous.inner hW.continuous).add
        (hq.continuous.mul (contDiff_divergence hW).continuous)
    have sT : HasCompactSupport fun x => ⟪fderiv ℝ (W s) x (W s x), W s x⟫_ℝ
        + ⟪W s x, fderiv ℝ (W s) x (W s x)⟫_ℝ :=
      hasCompactSupport_of_norm (r := r) fun x hx => by simp [(h.support s x hx).1]
    have sP : HasCompactSupport fun x =>
        ⟪gradient (q s) x, W s x⟫_ℝ + q s x * divergence (W s) x :=
      hasCompactSupport_of_norm (r := r) fun x hx => by
        simp [(h.support s x hx).1, (h.support s x hx).2.1]
    have h4 : ∫ x, deriv (fun s => ⟪W s x, W s x⟫_ℝ) s = 0 := by
      have h5 : ∀ x, deriv (fun s => ⟪W s x, W s x⟫_ℝ) s
          = -(⟪fderiv ℝ (W s) x (W s x), W s x⟫_ℝ + ⟪W s x, fderiv ℝ (W s) x (W s x)⟫_ℝ)
            - 2 * (⟪gradient (q s) x, W s x⟫_ℝ + q s x * divergence (W s) x) := by
        intro x
        have hx := (hasDerivAt_slice (h.solution.smooth_velocity.differentiable (by simp)
          (s, x))).differentiableAt.hasDerivAt
        rw [(hx.inner ℝ hx).deriv]
        have hm : deriv (fun s => W s x) s = -gradient (q s) x - fderiv ℝ (W s) x (W s x) := by
          rw [← h.solution.momentum s x]; abel
        simp only
        rw [hm, h.solution.divergence_free s x, real_inner_comm (W s x)]
        simp only [inner_sub_right, inner_neg_right, inner_sub_left, inner_neg_left]
        rw [real_inner_comm (gradient (q s) x), real_inner_comm (fderiv ℝ (W s) x (W s x))]
        ring
      simp_rw [h5]
      have i1 : Integrable fun x => -(⟪fderiv ℝ (W s) x (W s x), W s x⟫_ℝ
          + ⟪W s x, fderiv ℝ (W s) x (W s x)⟫_ℝ) := (cT.integrable_of_hasCompactSupport sT).neg
      have i2 : Integrable fun x => 2 * (⟪gradient (q s) x, W s x⟫_ℝ
          + q s x * divergence (W s) x) := (cP.integrable_of_hasCompactSupport sP).const_mul 2
      rw [integral_sub i1 i2, integral_neg, integral_const_mul, h2, h3]
      simp
    simp only at h1
    rwa [h4] at h1
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [real_inner_self_eq_norm_sq] using hconst

lemma tendsto_energy (g : Cutoff) (t : ℝ) :
    Tendsto (fun J => ∫ x, ‖approxField g J t x‖ ^ 2) atTop (𝓝 (∫ x, ‖limitField g t x‖ ^ 2)) := by
  obtain ⟨K, -, hK⟩ := exists_zeroMajorant_le g
  refine tendsto_integral_of_dominated_convergence (fun x => zeroMajorant g t x ^ 2)
    (fun J => ((contDiff_approxField g J t).continuous.norm.pow 2).aestronglyMeasurable) (hK t).1
    (fun J => ?_) ?_
  · filter_upwards [ae_ne_limitCentre t] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_approxField_le g J hx) 2
  · filter_upwards [ae_ne_limitCentre t] with x hx
    exact (tendsto_approxField_apply g hx).norm.pow 2

theorem limitField_energy (g : Cutoff) (t : ℝ) :
    ∫ x, ‖limitField g t x‖ ^ 2 = ∫ x, ‖limitField g 0 x‖ ^ 2 := by
  refine tendsto_nhds_unique (tendsto_energy g t) ((tendsto_energy g 0).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with J hJ
  obtain ⟨p, χ, h⟩ := approxField_compactEuler g hJ
  exact (h.energy t).symm

/-! ### The weak formulation -/

lemma limitField_weaklyDivergenceFree (g : Cutoff) (t : ℝ) :
    WeaklyDivergenceFree (limitField g t) := by
  intro φ hφ hc
  obtain ⟨K₂, hK₂⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hφ.continuous_fderiv (by simp))
  have hK₂0 : 0 ≤ K₂ := (norm_nonneg _).trans (hK₂ 0)
  have hψc : Continuous (gradient φ) := (contDiff_gradient hφ).continuous
  have hψb : ∀ x, ‖gradient φ x‖ ≤ K₂ := fun x => by rw [norm_gradient]; exact hK₂ x
  obtain ⟨τ, -, hτ, hτ1, hτ2⟩ := exists_approx_rate g (le_refl (1 : ℝ))
  rw [ENNReal.ofReal_one] at hτ1 hτ2
  have hui : Integrable (limitField g t) volume := by
    rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
    exact (hτ2 t).trans_lt ENNReal.ofReal_lt_top
  have hvi : ∀ J, Integrable (approxField g J t) volume := fun J =>
    (contDiff_approxField g J t).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_of_norm (approxField_support g J t))
  have hL : Tendsto (fun J => ∫ x, ⟪approxField g J t x, gradient φ x⟫_ℝ) atTop
      (𝓝 (∫ x, ⟪limitField g t x, gradient φ x⟫_ℝ)) := by
    refine tendsto_integral_of_eLpNorm_one (f := fun J => approxField g J t)
      (B := fun v x => ⟪v, gradient φ x⟫_ℝ) hK₂0 (fun J x => ?_)
      (fun J => integrable_inner_of_bound (hvi J) hψc hψb) (integrable_inner_of_bound hui hψc hψb)
      (fun J => (hvi J).1.sub hui.1) ?_
    · rw [← inner_sub_left]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hψb x) (norm_nonneg _)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.tendsto_ofReal hτ) (fun _ => bot_le) fun J => hτ1 J t
  have h0 : (fun J => ∫ x, ⟪approxField g J t x, gradient φ x⟫_ℝ) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop 1] with J hJ
    obtain ⟨p, χ, h⟩ := approxField_compactEuler g hJ
    rw [← weaklyDivergenceFree_of_smooth (contDiff_approxField g J t)
      (h.solution.divergence_free t) φ hφ hc]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only; rw [fderiv_eq_inner_gradient, real_inner_comm])
  have h1 := tendsto_nhds_unique (hL.congr' h0) tendsto_const_nhds
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only; rw [fderiv_eq_inner_gradient, real_inner_comm])

lemma limitField_continuous_L2 (g : Cutoff) (t : ℝ) :
    Tendsto (fun s => eLpNorm (fun x => limitField g s x - limitField g t x) 2 volume) (𝓝 t)
      (𝓝 0) := by
  obtain ⟨τ, hτ0, hτ, hτ1, -⟩ := exists_approx_rate g (q := 2) one_le_two
  rw [ENNReal.ofReal_ofNat] at hτ1
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  set e : ℝ := ε.toReal with he
  have he0 : 0 < e := ENNReal.toReal_pos hε.ne' hεt
  obtain ⟨J, hJ⟩ := (hτ.eventually_lt_const (by positivity : 0 < e / 3)).exists
  have hU := unitArea_nonneg
  set K : ℝ := ((2 * lam 1) ^ 2 * unitArea) ^ (2 : ℝ)⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  filter_upwards [eventually_uniform_slice (contDiff_approxField_joint g J).continuous
    (r := 2 * lam 1) (fun s x hx => approxField_support g J s x hx) t
    (by positivity : 0 < e / (3 * (K + 1)))] with s hs
  have m1 : ∀ r, AEStronglyMeasurable (approxField g J r) volume := fun r =>
    (contDiff_approxField g J r).continuous.aestronglyMeasurable
  have h1 : eLpNorm (fun x => approxField g J s x - approxField g J t x) 2 volume
      ≤ ENNReal.ofReal (e / 3) := by
    have h2 := eLpNorm_le_of_disc (c := 0) (r := 2 * lam 1) (q := 2)
      (M := e / (3 * (K + 1))) ((m1 s).sub (m1 t)) (by linarith [lam_pos 1]) (by positivity)
      one_le_two (fun x => hs x) (fun x hx => by
        rw [sub_zero] at hx
        simp [approxField_support g J s x hx, approxField_support g J t x hx])
    rw [ENNReal.ofReal_ofNat] at h2
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hK, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : (fun x => limitField g s x - limitField g t x)
      = (fun x => (approxField g J t x - limitField g t x)) - (fun x => approxField g J s x
        - limitField g s x) + fun x => approxField g J s x - approxField g J t x := by
    funext x; simp only [Pi.add_apply, Pi.sub_apply]; abel
  rw [h3]
  calc _ ≤ ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) := by
        refine (eLpNorm_add_le one_le_two).trans (add_le_add ((eLpNorm_sub_le one_le_two).trans
          (add_le_add ?_ ?_)) h1)
        · exact (hτ1 J t).trans (ENNReal.ofReal_le_ofReal hJ.le)
        · exact (hτ1 J s).trans (ENNReal.ofReal_le_ofReal hJ.le)
    _ = ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          show e / 3 + e / 3 + e / 3 = e by ring, he, ENNReal.ofReal_toReal hεt]

/-- The limit field is a weak solution of the Euler equations. -/
theorem limitField_isWeakEulerSolution (g : Cutoff) :
    IsWeakEulerSolution (limitField g 0) (limitField g) := by
  refine ⟨aestronglyMeasurable_limitField_joint g _, fun t _ => ?_, fun t _ =>
    (limitField_continuous_L2 g t).mono_left nhdsWithin_le_nhds,
    fun t _ => limitField_weaklyDivergenceFree g t, ae_eq_refl _, fun ψ hψ hc hdiv => ?_⟩
  · obtain ⟨τ, -, -, -, hτ2⟩ := exists_approx_rate g (q := 2) one_le_two
    rw [ENNReal.ofReal_ofNat] at hτ2
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hτ2 t).trans_lt ENNReal.ofReal_lt_top)
  -- the integrand as a function of the velocity
  set L : ℝ × Plane → (ℝ × Plane →L[ℝ] Plane) := fderiv ℝ ψ with hL
  have hLc : Continuous L := hψ.continuous_fderiv (by simp)
  have hLs : HasCompactSupport L := hc.fderiv (𝕜 := ℝ)
  obtain ⟨K₀, hK₀⟩ := hLs.exists_bound_of_continuous hLc
  have hK₀0 : 0 ≤ K₀ := (norm_nonneg _).trans (hK₀ 0)
  obtain ⟨R, hR0, hR⟩ := exists_cylinder hLs
  have e1 : ∀ z : ℝ × Plane, deriv (fun s => ψ (s, z.2)) z.1 = L z (1, 0) := fun z =>
    (hasDerivAt_slice (hψ.differentiable (by simp) (z.1, z.2))).deriv
  have e2 : ∀ (z : ℝ × Plane) (v : Plane), fderiv ℝ (fun y => ψ (z.1, y)) z.2 v = L z (0, v) :=
    fun z v => fderiv_slice (hψ.differentiable (by simp) (z.1, z.2)) v
  set F : Plane → ℝ × Plane → ℝ := fun v z => ⟪v, L z (1, 0)⟫_ℝ + ⟪v, L z (0, v)⟫_ℝ with hF
  have hFb : ∀ v z, ‖F v z‖ ≤ K₀ * (2 * (1 + ‖v‖ ^ 2)) := by
    intro v z
    have h1 : ‖L z (1, 0)‖ ≤ K₀ := by
      refine ((L z).le_opNorm _).trans ?_
      have : ‖((1 : ℝ), (0 : Plane))‖ = 1 := by simp [Prod.norm_def]
      rw [this, mul_one]; exact hK₀ z
    have h2 : ‖L z (0, v)‖ ≤ K₀ * ‖v‖ := by
      refine ((L z).le_opNorm _).trans ?_
      have : ‖((0 : ℝ), v)‖ = ‖v‖ := by simp [Prod.norm_def]
      rw [this]; exact mul_le_mul_of_nonneg_right (hK₀ z) (norm_nonneg _)
    have h3 : ‖F v z‖ ≤ ‖v‖ * K₀ + ‖v‖ * (K₀ * ‖v‖) :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))))
    have h4 : ‖v‖ + ‖v‖ ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
    calc _ ≤ K₀ * (‖v‖ + ‖v‖ ^ 2) := h3.trans (le_of_eq (by ring))
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hK₀0
  have hF0 : ∀ v z, (R < |z.1| ∨ R < ‖z.2‖) → F v z = 0 := fun v z hz => by
    rw [hF]; simp only; rw [show L z = 0 from hR z.1 z.2 hz]; simp
  have hFc : ∀ z, Continuous fun v => F v z := fun z => by
    rw [hF]; simp only
    have : Continuous fun v : Plane => L z (0, v) :=
      (L z).continuous.comp (Continuous.prodMk_right 0)
    exact (continuous_id.inner continuous_const).add (continuous_id.inner this)
  -- the majorant
  obtain ⟨K, hK0, hK⟩ := exists_zeroMajorant_le g
  set S : Set (ℝ × Plane) := Icc (-R) R ×ˢ Metric.closedBall (0 : Plane) R with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_closedBall
  set b : ℝ × Plane → ℝ := S.indicator fun z =>
    K₀ * (2 * (1 + zeroMajorant g z.1 z.2 ^ 2)) with hb
  have hbi : Integrable b volume := by
    rw [hb, integrable_indicator_iff hSm]
    refine Integrable.const_mul (Integrable.const_mul (Integrable.add ?_ ?_) 2) K₀
    · refine integrable_const_iff.2 (Or.inr ⟨?_⟩)
      rw [Measure.restrict_apply_univ]
      exact (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top
    · rw [hS, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hmeas : AEStronglyMeasurable (fun z : ℝ × Plane => zeroMajorant g z.1 z.2 ^ 2)
          ((volume.restrict (Icc (-R) R)).prod
            (volume.restrict (Metric.closedBall (0 : Plane) R))) := by
        refine ((aestronglyMeasurable_zeroMajorant_joint g
          (volume.restrict (Icc (-R) R))).mono_measure ?_).pow 2
        exact Measure.prod_mono le_rfl Measure.restrict_le_self
      rw [integrable_prod_iff hmeas]
      refine ⟨ae_of_all _ fun t => (hK t).1.restrict, ?_⟩
      refine Integrable.of_bound (C := K ^ 2) hmeas.norm.integral_prod_right' (ae_of_all _
        fun t => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have : ∀ x, ‖zeroMajorant g t x ^ 2‖ = zeroMajorant g t x ^ 2 := fun x =>
        Real.norm_of_nonneg (sq_nonneg _)
      simp only [this]
      exact (setIntegral_le_integral (hK t).1 (ae_of_all _ fun x => sq_nonneg _)).trans (hK t).2
  have hne : ∀ᵐ z : ℝ × Plane, z.2 ≠ limitCentre z.1 := by
    rw [Measure.volume_eq_prod]; exact ae_prod_ne_limitCentre volume
  have hlim1 : Tendsto (fun J => ∫ z in Ioi (0 : ℝ) ×ˢ (univ : Set Plane),
      F (approxField g J z.1 z.2) z) atTop
      (𝓝 (∫ z in Ioi (0 : ℝ) ×ˢ (univ : Set Plane), F (limitField g z.1 z.2) z)) := by
    refine tendsto_integral_of_dominated_convergence b (fun J => ?_) hbi.restrict (fun J => ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_
      have c1 := (contDiff_approxField_joint g J).continuous
      rw [hF]; simp only
      exact (c1.inner (hLc.clm_apply continuous_const)).add
        (c1.inner (hLc.clm_apply (continuous_const.prodMk c1)))
    · filter_upwards [ae_restrict_of_ae hne] with z hz
      by_cases hzS : z ∈ S
      · rw [hb, indicator_of_mem hzS]
        refine (hFb _ z).trans (mul_le_mul_of_nonneg_left ?_ hK₀0)
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_approxField_le g J hz) 2
        linarith
      · rw [hb, indicator_of_notMem hzS, hF0 _ z ?_, norm_zero]
        by_contra hcon
        push Not at hcon
        exact hzS ⟨abs_le.1 hcon.1, by simpa using hcon.2⟩
    · filter_upwards [ae_restrict_of_ae hne] with z hz
      exact ((hFc z).tendsto _).comp (tendsto_approxField_apply g hz)
  -- the initial term
  have hψ0 : Continuous fun x => ψ (0, x) := (contDiff_slice hψ 0).continuous
  obtain ⟨K₁, hK₁⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hK₁0 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ 0)
  obtain ⟨τ, -, hτ, hτ1, hτ2⟩ := exists_approx_rate g (le_refl (1 : ℝ))
  rw [ENNReal.ofReal_one] at hτ1 hτ2
  have hui : Integrable (limitField g 0) volume := by
    rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
    exact (hτ2 0).trans_lt ENNReal.ofReal_lt_top
  have hvi : ∀ J, Integrable (approxField g J 0) volume := fun J =>
    (contDiff_approxField g J 0).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_of_norm (approxField_support g J 0))
  have hlim2 : Tendsto (fun J => ∫ x, ⟪approxField g J 0 x, ψ (0, x)⟫_ℝ) atTop
      (𝓝 (∫ x, ⟪limitField g 0 x, ψ (0, x)⟫_ℝ)) := by
    refine tendsto_integral_of_eLpNorm_one (f := fun J => approxField g J 0)
      (B := fun v x => ⟪v, ψ (0, x)⟫_ℝ) hK₁0 (fun J x => ?_)
      (fun J => integrable_inner_of_bound (hvi J) hψ0 fun x => hK₁ _)
      (integrable_inner_of_bound hui hψ0 fun x => hK₁ _)
      (fun J => (hvi J).1.sub hui.1) ?_
    · rw [← inner_sub_left]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hK₁ _) (norm_nonneg _)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.tendsto_ofReal hτ) (fun _ => bot_le) fun J => hτ1 J 0
  -- the identity for the approximations
  have hid : (fun J => (∫ z in Ioi (0 : ℝ) ×ˢ (univ : Set Plane), F (approxField g J z.1 z.2) z)
      + ∫ x, ⟪approxField g J 0 x, ψ (0, x)⟫_ℝ) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop 1] with J hJ
    obtain ⟨p, χ, h⟩ := approxField_compactEuler g hJ
    have h1 := weak_identity h.solution hψ hc
    have h2 : ∫ z in Ioi (0 : ℝ) ×ˢ (univ : Set Plane), F (approxField g J z.1 z.2) z
        = -∫ x, ⟪approxField g J 0 x, ψ (0, x)⟫_ℝ := by
      rw [← h1]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun z hz => ?_
      change F (approxField g J z.1 z.2) z = _
      rw [hdiv z.1 (le_of_lt hz.1) z.2, mul_zero, add_zero, e1, e2]
    rw [h2]; ring
  have hfin := tendsto_nhds_unique ((hlim1.add hlim2).congr' hid) tendsto_const_nhds
  have h3 : ∀ z : ℝ × Plane, ⟪limitField g z.1 z.2, deriv (fun s => ψ (s, z.2)) z.1⟫_ℝ
      + ⟪limitField g z.1 z.2, fderiv ℝ (fun y => ψ (z.1, y)) z.2 (limitField g z.1 z.2)⟫_ℝ
      = F (limitField g z.1 z.2) z := fun z => by rw [e1, e2]
  simp_rw [h3]
  exact hfin

end NestedVortices
