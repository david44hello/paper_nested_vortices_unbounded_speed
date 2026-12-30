-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.UniquenessTransport

/-!
# The estimate of the momentum pairing at one time
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- The sum of the commutator errors. -/
def remErr (g : Cutoff) (G : ℝ) (z : Plane) (ρ : Plane → ℝ) (a b : Plane → Plane) : ℝ :=
  ∑ i, (Real.sqrt (remMass g z ρ a b 0 i) * Real.sqrt G
    + Real.sqrt (remMass g z ρ a b 1 i) * Real.sqrt G)

section
variable {M W : ℝ} {a b : Plane → Plane} (h : PairData M W a b)
include h

lemma PairData.locallyIntegrable_sub : LocallyIntegrable (fun x => a x - b x) volume :=
  (locallyIntegrable_of_bdd h.am h.aM).sub h.bs.continuous.locallyIntegrable

/-- The momentum pairing splits into the transport terms and the pressure term. -/
lemma PairData.pairing_eq {ρ : Plane → ℝ} (hρ : IsMol ρ) (g : Cutoff) (z : Plane)
    {p q : Plane → ℝ} (hp : LocallyIntegrable p volume) (hq : LocallyIntegrable q volume)
    {Φ : Fin 2 → Plane → ℝ} (hΦ : Φ = fun i => uconv ρ (locF ρ (localCutoff g z) a b i)) :
    momentumPairing a b p q (localTest ρ (localCutoff g z) fun x => a x - b x)
      = (∑ i, ((∫ x, dif a b 0 x * (b x i * pd 0 (Φ i) x))
            + ∫ x, dif a b 1 x * (b x i * pd 1 (Φ i) x)))
        + (∑ i, ((∫ x, a x 0 * dif a b i x * pd 0 (Φ i) x)
            + ∫ x, a x 1 * dif a b i x * pd 1 (Φ i) x))
        + ((∫ x, p x * (pd 0 (Φ 0) x + pd 1 (Φ 1) x))
            - ∫ x, q x * (pd 0 (Φ 0) x + pd 1 (Φ 1) x)) := by
  have hθ := contDiff_localCutoff g z
  have hθc := hasCompactSupport_localCutoff g z
  have hd := h.locallyIntegrable_sub
  have hΦs : ∀ i, ContDiff ℝ ∞ (Φ i) := fun i => by
    rw [hΦ]
    exact contDiff_uconv hρ.smooth hρ.compact
      (h.contDiff_locF hρ hθ i).continuous.locallyIntegrable
  have hΦc : ∀ i, HasCompactSupport (Φ i) := fun i => by
    rw [hΦ]
    exact hasCompactSupport_uconv hρ.compact (hasCompactSupport_locF hθc i)
  have hco : ∀ i, (fun y => localTest ρ (localCutoff g z) (fun x => a x - b x) y i) = Φ i :=
    fun i => by
      rw [hΦ]
      exact funext fun x => localTest_apply hρ.smooth hρ.compact hθ hd x i
  rw [momentumPairing_eq h.am h.bm h.aM h.bMae hp hq (contDiff_localTest hρ.smooth hρ.compact hθ hd)
    (hasCompactSupport_localTest hρ.smooth hρ.compact hθ hθc hd)]
  simp only [hco]
  have hquad : ∀ k i : Fin 2,
      (∫ x, a x k * a x i * pd k (Φ i) x) - ∫ x, b x k * b x i * pd k (Φ i) x
      = (∫ x, dif a b k x * (b x i * pd k (Φ i) x)) + ∫ x, a x k * dif a b i x * pd k (Φ i) x := by
    intro k i
    have hP := (contDiff_pd (hΦs i) k).continuous
    have hPc := hasCompactSupport_pd (hΦc i) k
    have i1 : Integrable (fun x => a x k * a x i * pd k (Φ i) x) volume :=
      integrable_mul_test (locallyIntegrable_quad h.am h.aM k i) hP hPc
    have i2 : Integrable (fun x => b x k * b x i * pd k (Φ i) x) volume :=
      integrable_mul_test (locallyIntegrable_quad h.bm h.bMae k i) hP hPc
    have i3 : Integrable (fun x => dif a b k x * (b x i * pd k (Φ i) x)) volume :=
      integrable_mul_test (h.difl k) ((contDiff_coord h.bs i).continuous.mul hP) hPc.mul_left
    have i4 : Integrable (fun x => a x k * dif a b i x * pd k (Φ i) x) volume :=
      integrable_mul_test (h.locallyIntegrable_mul_dif k i) hP hPc
    rw [← integral_sub i1 i2, ← integral_add i3 i4]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change a x k * a x i * pd k (Φ i) x - b x k * b x i * pd k (Φ i) x
      = (a x k - b x k) * (b x i * pd k (Φ i) x) + a x k * (a x i - b x i) * pd k (Φ i) x
    ring
  have hpr : ∀ {r : Plane → ℝ}, LocallyIntegrable r volume →
      ∫ x, r x * (pd 0 (Φ 0) x + pd 1 (Φ 1) x)
        = (∫ x, r x * pd 0 (Φ 0) x) + ∫ x, r x * pd 1 (Φ 1) x := by
    intro r hr
    have j0 : Integrable (fun x => r x * pd 0 (Φ 0) x) volume := integrable_mul_test hr
      (contDiff_pd (hΦs 0) 0).continuous (hasCompactSupport_pd (hΦc 0) 0)
    have j1 : Integrable (fun x => r x * pd 1 (Φ 1) x) volume := integrable_mul_test hr
      (contDiff_pd (hΦs 1) 1).continuous (hasCompactSupport_pd (hΦc 1) 1)
    rw [← integral_add j0 j1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change r x * (pd 0 (Φ 0) x + pd 1 (Φ 1) x) = r x * pd 0 (Φ 0) x + r x * pd 1 (Φ 1) x
    ring
  rw [hpr hp, hpr hq]
  unfold flux
  simp only [Fin.sum_univ_two]
  linear_combination hquad 0 0 + hquad 1 0 + hquad 0 1 + hquad 1 1

end

/-- The estimate with the weighted energy and the commutator errors. -/
lemma exists_pairing_le (g : Cutoff) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 < C) (W : ℝ) :
    ∃ L G : ℝ, 0 ≤ L ∧ ∀ (a b : Plane → Plane) (p q : Plane → ℝ) (z : Plane) (ρ : Plane → ℝ),
      PairData M W a b → IsMol ρ → IsCanonicalPressure a p → IsCanonicalPressure b q →
      PressureControl C M a b →
      |momentumPairing a b p q (localTest ρ (localCutoff g z) fun x => a x - b x)|
        ≤ L * wen z a b + remErr g G z ρ a b := by
  obtain ⟨K, hK0, hK⟩ := exists_pd_localCutoff_le g
  have hdec : 0 ≤ ∫ y, decay y := integral_nonneg decay_nonneg
  have hm := etaMass_nonneg g
  refine ⟨4 * M + 2 * (M * K) + 4 * (M * (1 + C * (4 * K ^ 2)
      + C ^ 2 * (4 * K ^ 2) * etaMass g * (216 * ∫ y, decay y))),
    (4 * M * K) ^ 2 * etaMass g + (W + 2 * M + 4 * M * K) ^ 2 * etaMass g, by positivity,
    fun a b p q z ρ h hρ hp hq hctrl => ?_⟩
  have hθ := contDiff_localCutoff g z
  have hF := fun i => h.contDiff_locF hρ hθ i
  have hFc := fun i => hasCompactSupport_locF (ρ := ρ) (a := a) (b := b)
    (hasCompactSupport_localCutoff g z) i
  have hF0 : ∀ (i : Fin 2) (y : Plane), 3 / 2 < ‖y - z‖ →
      locF ρ (localCutoff g z) a b i y = 0 := by
    intro i y hy
    change localCutoff g z y * _ = 0
    rw [localCutoff_eq_zero g hy, zero_mul]
  have hb := fun i => h.transport_b (z := z)
    (contDiff_uconv hρ.smooth hρ.compact (hF i).continuous.locallyIntegrable)
    (fun x hx => uconv_eq_zero hρ.supp (hF0 i) (by linarith)) (h.integral_sq_test_le hρ g z i) i
  have ha := fun i => h.transport_a hρ g z (hK z) i
    (fun k => h.integral_sq_pd_locF_le hρ g z (hK z) k i)
  have hpr := h.pressure_le hρ g z (hK z) hC hp hq hctrl
  rw [h.pairing_eq hρ g z hp.1 hq.1 rfl]
  unfold remErr
  simp only [Fin.sum_univ_two] at *
  have b0 := abs_le.1 (hb 0)
  have b1 := abs_le.1 (hb 1)
  have a0 := abs_le.1 (ha 0)
  have a1 := abs_le.1 (ha 1)
  have p0 := abs_le.1 hpr
  rw [abs_le]
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, a0.1, a0.2, a1.1, a1.2, p0.1, p0.2]

/-- At one time the momentum pairing with the localized mollified difference is bounded by the
supremum `D` of the local energies of the difference, up to an error that tends to zero with the
mollification. -/
theorem momentumPairing_localTest_le (g : Cutoff) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 < C) (W : ℝ) :
    ∃ L B : ℝ, 0 < L ∧ 0 ≤ B ∧ ∀ (a b : Plane → Plane) (p q : Plane → ℝ) (z : Plane) (D : ℝ),
      AEStronglyMeasurable a volume → ContDiff ℝ ∞ b → (∀ᵐ x, ‖a x‖ ≤ M) →
      (∀ x, ‖b x‖ ≤ M ∧ ‖fderiv ℝ b x‖ ≤ M) → WeaklyDivergenceFree a →
      (∀ x, divergence b x = 0) → (∃ w, HasWeakVorticity a w ∧ ∀ᵐ x, |w x| ≤ W) →
      IsCanonicalPressure a p → IsCanonicalPressure b q → PressureControl C M a b → 0 ≤ D →
      (∀ ζ, ∫ x in Metric.ball ζ (1 / 2), ‖a x - b x‖ ^ 2 ≤ D) →
      (∀ n, |momentumPairing a b p q
          (localTest (mol n) (localCutoff g z) fun x => a x - b x)| ≤ B) ∧
        ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n,
          2 * momentumPairing a b p q (localTest (mol n) (localCutoff g z) fun x => a x - b x)
            ≤ L * D + err n := by
  obtain ⟨L, G, hL, hmain⟩ := exists_pairing_le g hM hC W
  obtain ⟨K, hK, hen⟩ := exists_weighted_energy
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = volume.real (Metric.ball (0 : Plane) (1 / 2)) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [hv]; exact measureReal_nonneg
  have hm := etaMass_nonneg g
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt ((4 * M ^ 2) ^ 2 * etaMass g) * Real.sqrt G := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  refine ⟨2 * L * (216 * K) + 1, L * (216 * (K * ((2 * M) ^ 2 * v))) + 4 * R, by positivity,
    by positivity, ?_⟩
  intro a b p q z D ham hbs haM hbM hadiv hbdiv hvort hp hq hctrl hD0 hD
  have h : PairData M W a b := ⟨ham, hbs, haM, hbM, hadiv, hbdiv, hvort⟩
  have hem : AEStronglyMeasurable (fun x => ‖a x - b x‖ ^ 2) volume := (h.am.sub h.bm).norm.pow 2
  have heB : ∀ᵐ x, ‖a x - b x‖ ^ 2 ≤ (2 * M) ^ 2 := by
    filter_upwards [haM] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by linarith [norm_sub_le (a x) (b x), (hbM x).1]) 2
  have hwen : ∀ D' : ℝ, (∀ ζ, ∫ x in Metric.ball ζ (1 / 2), ‖a x - b x‖ ^ 2 ≤ D') →
      wen z a b ≤ 216 * (K * D') := by
    intro D' hD'
    obtain ⟨hi, hle⟩ := hen z (fun x => ‖a x - b x‖ ^ 2) ((2 * M) ^ 2) D' hem
      (fun _ => sq_nonneg _) heB hD'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (by norm_num))
    rw [← integral_const_mul]
    refine integral_mono (h.integrable_wen z) (hi.const_mul 216) fun x => ?_
    change wgt z x * ‖a x - b x‖ ^ 2 ≤ 216 * (decay (x - z) * ‖a x - b x‖ ^ 2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (wgt_le z x) (sq_nonneg _)
  have htriv : ∀ ζ, ∫ x in Metric.ball ζ (1 / 2), ‖a x - b x‖ ^ 2 ≤ (2 * M) ^ 2 * v := by
    intro ζ
    have hfin : volume (Metric.ball ζ (1 / 2 : ℝ)) ≠ ⊤ := measure_ball_lt_top.ne
    calc ∫ x in Metric.ball ζ (1 / 2), ‖a x - b x‖ ^ 2
        ≤ ∫ _x in Metric.ball ζ (1 / 2), (2 * M) ^ 2 := by
          refine integral_mono_ae ?_ (integrableOn_const hfin) (ae_restrict_of_ae heB)
          exact Measure.integrableOn_of_bounded (M := (2 * M) ^ 2) hfin hem
            (ae_restrict_of_ae (heB.mono fun x hx => by
              rwa [Real.norm_of_nonneg (sq_nonneg _)]))
      _ = (2 * M) ^ 2 * v := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, hv]
          congr 1
          exact Measure.addHaar_real_ball_center volume ζ (1 / 2)
  have hrem : ∀ (n : ℕ) (k i : Fin 2),
      Real.sqrt (remMass g z (mol n) a b k i) * Real.sqrt G ≤ R := by
    intro n k i
    rw [hR]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (h.remMass_le (isMol_mol n) g z k i))
      (Real.sqrt_nonneg _)
  refine ⟨fun n => ?_, fun n => 2 * remErr g G z (mol n) a b, ?_, fun n => ?_⟩
  · refine (hmain a b p q z (mol n) h (isMol_mol n) hp hq hctrl).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left (hwen _ htriv) hL) ?_
    unfold remErr
    rw [Fin.sum_univ_two]
    linarith [hrem n 0 0, hrem n 1 0, hrem n 0 1, hrem n 1 1]
  · have h1 : ∀ k i : Fin 2, Tendsto
        (fun n => Real.sqrt (remMass g z (mol n) a b k i) * Real.sqrt G) atTop (𝓝 0) := by
      intro k i
      have h2 := ((h.tendsto_remMass g z k i).sqrt).mul_const (Real.sqrt G)
      rwa [Real.sqrt_zero, zero_mul] at h2
    have h3 := (((h1 0 0).add (h1 1 0)).add ((h1 0 1).add (h1 1 1))).const_mul 2
    simp only [add_zero, mul_zero] at h3
    refine h3.congr fun n => ?_
    unfold remErr
    rw [Fin.sum_univ_two]
  · have h1 := (le_abs_self _).trans (hmain a b p q z (mol n) h (isMol_mol n) hp hq hctrl)
    have h2 := mul_le_mul_of_nonneg_left (hwen D hD) hL
    nlinarith

end NestedVortices
