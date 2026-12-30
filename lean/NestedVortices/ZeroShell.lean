-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.ZeroDefs
public import NestedVortices.Calculus

/-!
# Lemmas 6.1 and 6.2: the numbers and the velocity in the shells
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### The numbers -/

lemma lam_pos (m : ℕ) : 0 < lam m := by unfold lam; positivity

lemma lam_succ (m : ℕ) : lam (m + 1) = lam m / 9 := by
  unfold lam; rw [pow_succ, mul_inv]; ring

lemma lam_le_of_lt {k m : ℕ} (h : k < m) : lam m ≤ lam k / 9 := by
  rw [← lam_succ]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma amp_nonneg (m : ℕ) : 0 ≤ amp m := by unfold amp; positivity

lemma speed_nonneg (m : ℕ) : 0 ≤ speed m := div_nonneg (amp_nonneg m) (lam_pos m).le

lemma totalSpeed_nonneg (m : ℕ) : 0 ≤ totalSpeed m :=
  Finset.sum_nonneg fun k _ => speed_nonneg k

lemma coeff_nonneg (m : ℕ) : 0 ≤ coeff m := mul_nonneg (lam_pos m).le (totalSpeed_nonneg m)

lemma totalSpeed_succ (m : ℕ) : totalSpeed (m + 1) = totalSpeed m + speed (m + 1) := by
  unfold totalSpeed; rw [Finset.sum_Icc_succ_top (by omega)]

lemma coeff_succ (m : ℕ) : coeff (m + 1) = amp (m + 1) + coeff m / 9 := by
  have h := (lam_pos (m + 1)).ne'
  rw [coeff, totalSpeed_succ, speed, mul_add, mul_div_cancel₀ _ h, coeff, lam_succ]; ring

lemma coeff_zero : coeff 0 = 0 := by simp [coeff, totalSpeed]

lemma amp_le_succ {m : ℕ} (hm : 1 ≤ m) : amp m ≤ 3 / 2 * amp (m + 1) := by
  unfold amp
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 0 < Real.sqrt m := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have h3 : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 3 / 2 * Real.sqrt m := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
      ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt; push_cast; linarith
  rw [← div_eq_mul_inv, le_div_iff₀ h2, inv_mul_le_iff₀ h1]; linarith

/-- **Lemma 6.2**, first part. -/
theorem amp_le_coeff {m : ℕ} (hm : 1 ≤ m) : amp m ≤ coeff m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [coeff_succ]; linarith [coeff_nonneg n]

theorem coeff_le {m : ℕ} (hm : 1 ≤ m) : coeff m ≤ 6 / 5 * amp m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have := coeff_succ 0
    rw [coeff_zero, zero_add] at this
    rw [this]; linarith [amp_nonneg 1]
  | succ n hn ih => rw [coeff_succ]; linarith [amp_le_succ hn]

theorem six_mul_totalSpeed_le {m : ℕ} (hm : 1 ≤ m) : 6 * totalSpeed m ≤ totalSpeed (m + 1) := by
  have hl := lam_pos m
  have h1 : totalSpeed m = coeff m / lam m := by
    rw [coeff, mul_div_cancel_left₀ _ hl.ne']
  have h2 : speed (m + 1) = 9 * amp (m + 1) / lam m := by
    rw [speed, lam_succ]; field_simp
  have h3 : 5 * (coeff m / lam m) ≤ 9 * amp (m + 1) / lam m := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith [coeff_le hm, amp_le_succ hm]) hl.le
  rw [totalSpeed_succ, h2, h1]; linarith

lemma tendsto_amp : Tendsto amp atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_coeff : Tendsto coeff atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall coeff_nonneg) ?_
    (by simpa using tendsto_amp.const_mul (6 / 5))
  filter_upwards [eventually_ge_atTop 1] with m hm using coeff_le hm

/-- **Lemma 6.2**, second part: the alternating series converges. -/
theorem exists_tendsto_alternating :
    ∃ S : ℝ, Tendsto (fun n : ℕ => ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * coeff m) atTop (𝓝 S) := by
  have hanti : Antitone fun i : ℕ => amp (i + 1) := by
    intro i j hij
    unfold amp
    refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
    exact_mod_cast Nat.add_le_add_right hij 1
  obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero
    (tendsto_amp.comp (tendsto_add_atTop_nat 1))
  have key : ∀ n : ℕ, ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * coeff m
      = 9 / 10 * (-∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * amp (i + 1))
        + 1 / 10 * ((-1) ^ n * coeff n) := by
    intro n
    induction n with
    | zero => simp [coeff_zero]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, coeff_succ, pow_succ]
      ring
  have h0 : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n * coeff n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_coeff
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (coeff_nonneg n)]
  refine ⟨9 / 10 * (-l) + 1 / 10 * 0, ?_⟩
  simp_rw [key]
  exact (hl.neg.const_mul _).add (h0.const_mul _)

theorem not_summable_coeff_sq : ¬ Summable fun k : ℕ => coeff (k + 1) ^ 2 := by
  intro h
  have h1 : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
    have h2 : 1 / ((k + 1 : ℕ) : ℝ) = amp (k + 1) ^ 2 := by
      rw [amp, inv_pow, Real.sq_sqrt (by positivity), one_div]
    rw [h2]
    exact pow_le_pow_left₀ (amp_nonneg _) (amp_le_coeff (by omega)) 2
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) 1).1 h1)

/-! ### The centres -/

lemma contDiff_unitVec : ContDiff ℝ ∞ unitVec := by
  have : unitVec = fun θ => Real.cos θ • basisVec 0 + Real.sin θ • basisVec 1 := by
    funext θ; ext i; fin_cases i <;> simp
  rw [this]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma contDiff_phase (m : ℕ) : ContDiff ℝ ∞ (phase m) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

lemma contDiff_centre_term (i : ℕ) : ContDiff ℝ ∞ fun t => lam i • unitVec (phase i t) :=
  ContDiff.const_smul (lam i) (contDiff_unitVec.comp (contDiff_phase i))

theorem contDiff_zeroCentre (m : ℕ) : ContDiff ℝ ∞ (zeroCentre m) := by
  unfold zeroCentre
  exact ContDiff.sum fun i _ => contDiff_centre_term i

lemma sum_Ico_lam {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, lam i = 9 / 8 * lam m - 9 / 8 * lam n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih, lam_succ]; ring

lemma zeroCentre_sub {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (t : ℝ) :
    zeroCentre n t - zeroCentre m t = ∑ i ∈ Finset.Ico m n, lam i • unitVec (phase i t) := by
  unfold zeroCentre
  rw [← Finset.sum_Ico_consecutive _ hm hmn, add_sub_cancel_left]

lemma norm_zeroCentre_sub_le' {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (t : ℝ) :
    ‖zeroCentre n t - zeroCentre m t‖ ≤ 9 / 8 * lam m - 9 / 8 * lam n := by
  rw [zeroCentre_sub hm hmn, ← sum_Ico_lam hmn]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg (lam_pos i).le]

theorem norm_zeroCentre_sub_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (t : ℝ) :
    ‖zeroCentre n t - zeroCentre m t‖ ≤ 9 / 8 * lam m :=
  (norm_zeroCentre_sub_le' hm hmn t).trans (by linarith [lam_pos n])

lemma summable_lam : Summable fun i : ℕ => lam (i + 1) := by
  have : (fun i : ℕ => lam (i + 1)) = fun i : ℕ => (1 / 9 : ℝ) * (1 / 9) ^ i := by
    funext i; unfold lam; rw [pow_succ, mul_inv, one_div, inv_pow]; ring
  rw [this]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma norm_centre_term (i : ℕ) (t : ℝ) :
    ‖lam (i + 1) • unitVec (phase (i + 1) t)‖ ≤ lam (i + 1) := by
  rw [norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg (lam_pos _).le]

lemma tendsto_zeroCentre (t : ℝ) :
    Tendsto (fun n => zeroCentre n t) atTop (𝓝 (limitCentre t)) := by
  have h : HasSum (fun i : ℕ => lam (i + 1) • unitVec (phase (i + 1) t)) (limitCentre t) :=
    (Summable.of_norm_bounded summable_lam fun i => norm_centre_term i t).hasSum
  refine (tendsto_add_atTop_iff_nat 1).1 (h.tendsto_sum_nat.congr fun n => ?_)
  unfold zeroCentre
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i => lam i • unitVec (phase i t)) 0 n 1]

theorem norm_limitCentre_sub_le {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ‖limitCentre t - zeroCentre m t‖ ≤ 9 / 8 * lam m := by
  refine le_of_tendsto ((tendsto_zeroCentre t).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop m] with n hn using norm_zeroCentre_sub_le hm hn t

theorem continuous_limitCentre : Continuous limitCentre := by
  unfold limitCentre
  exact continuous_tsum (fun i => (contDiff_centre_term (i + 1)).continuous) summable_lam
    norm_centre_term

/-- The term with index `m` vanishes at distance more than `(25/8) λ_m` from `Y_∞(t)`. -/
theorem zeroVortex_eq_zero (g : Cutoff) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} {x : Plane}
    (hx : 25 / 8 * lam m < ‖x - limitCentre t‖) : zeroVortex g m (x - zeroCentre m t) = 0 := by
  refine scaledVortex_of_ge g _ (lam_pos m) ?_
  have h1 := norm_limitCentre_sub_le hm t
  have h2 : ‖x - limitCentre t‖ ≤ ‖x - zeroCentre m t‖ + ‖limitCentre t - zeroCentre m t‖ := by
    rw [show x - limitCentre t = (x - zeroCentre m t) - (limitCentre t - zeroCentre m t) by abel]
    exact norm_sub_le _ _
  linarith

/-! ### The shells -/

/-- A point outside the disc of level `k` is outside the discs of all smaller levels. -/
lemma outside_of_outside {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {t : ℝ} {x : Plane}
    (hx : 2 * lam k < ‖x - zeroCentre k t‖) : 2 * lam n < ‖x - zeroCentre n t‖ := by
  induction n, hkn using Nat.le_induction with
  | base => exact hx
  | succ n hn ih =>
    have h1 := norm_zeroCentre_sub_le' (hk.trans hn) (Nat.le_succ n) t
    have h2 : ‖x - zeroCentre n t‖
        ≤ ‖x - zeroCentre (n + 1) t‖ + ‖zeroCentre (n + 1) t - zeroCentre n t‖ := by
      rw [show x - zeroCentre n t
        = (x - zeroCentre (n + 1) t) + (zeroCentre (n + 1) t - zeroCentre n t) by abel]
      exact norm_add_le _ _
    rw [Nat.succ_eq_add_one, lam_succ] at h1
    rw [lam_succ]
    linarith [lam_pos n]

/-- The disc of level `m` lies in the cores of all larger levels. -/
lemma zero_core {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) {t : ℝ} {x : Plane}
    (hx : ‖x - zeroCentre m t‖ ≤ 2 * lam m) : ‖x - zeroCentre k t‖ ≤ 3 / 2 * lam k := by
  have h1 := norm_zeroCentre_sub_le' hk hkm.le t
  have h2 := lam_le_of_lt hkm
  have h3 : ‖x - zeroCentre k t‖ ≤ ‖x - zeroCentre m t‖ + ‖zeroCentre m t - zeroCentre k t‖ := by
    rw [show x - zeroCentre k t = (x - zeroCentre m t) + (zeroCentre m t - zeroCentre k t) by abel]
    exact norm_add_le _ _
  linarith [lam_pos k]

lemma zeroVortex_of_outside (g : Cutoff) {n : ℕ} {t : ℝ} {x : Plane}
    (hx : 2 * lam n < ‖x - zeroCentre n t‖) : zeroVortex g n (x - zeroCentre n t) = 0 :=
  scaledVortex_of_ge g _ (lam_pos n) hx.le

/-- The sum of the levels up to `m` in the disc of level `m`. -/
lemma approxField_eq (g : Cutoff) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} {x : Plane}
    (hx : ‖x - zeroCentre m t‖ ≤ 2 * lam m) :
    approxField g m t x = partialVelocity (m - 1) t
      + (totalSpeed (m - 1) + speed m * g.toFun (‖x - zeroCentre m t‖ / lam m))
        • perp (x - zeroCentre m t) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold approxField
  rw [Finset.sum_Icc_succ_top (by omega)]
  have h1 : ∀ k ∈ Finset.Icc 1 n, zeroVortex g k (x - zeroCentre k t)
      = speed k • perp (x - zeroCentre (n + 1) t)
        + ∑ i ∈ Finset.Ico k (n + 1), (speed k * lam i) • perp (unitVec (phase i t)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [zeroVortex, scaledVortex_of_le g _ (lam_pos k) (zero_core hk.1 (by omega) hx),
      show x - zeroCentre k t = (x - zeroCentre (n + 1) t)
        + (zeroCentre (n + 1) t - zeroCentre k t) by abel,
      zeroCentre_sub hk.1 (by omega), perp_add, smul_add, perp_sum, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [perp_smul, smul_smul]
  have h2 : ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Ico k (n + 1),
      (speed k * lam i) • perp (unitVec (phase i t)) = partialVelocity n t := by
    rw [Finset.sum_comm' (s' := fun i => Finset.Icc 1 i) (t' := Finset.Icc 1 n)
      (fun k i => by simp only [Finset.mem_Icc, Finset.mem_Ico]; omega)]
    unfold partialVelocity
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, ← Finset.sum_mul, coeff, totalSpeed, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2, ← Finset.sum_smul, add_smul]
  rw [show zeroVortex g (n + 1) (x - zeroCentre (n + 1) t)
    = (speed (n + 1) * g.toFun (‖x - zeroCentre (n + 1) t‖ / lam (n + 1)))
      • perp (x - zeroCentre (n + 1) t) by rw [zeroVortex, scaledVortex, smul_smul]]
  unfold totalSpeed; abel

lemma approxField_same (g : Cutoff) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} {x : Plane}
    (hx : ‖x - zeroCentre m t‖ ≤ 2 * lam m) :
    ‖approxField g m t x - partialVelocity (m - 1) t‖ ≤ 2 * coeff m := by
  rw [approxField_eq g hm hx, add_sub_cancel_left, norm_smul, norm_perp, Real.norm_of_nonneg
    (add_nonneg (totalSpeed_nonneg _) (mul_nonneg (speed_nonneg _) (g.nonneg _)))]
  have h1 : totalSpeed (m - 1) + speed m * g.toFun (‖x - zeroCentre m t‖ / lam m)
      ≤ totalSpeed m := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [totalSpeed_succ, Nat.add_sub_cancel]
    linarith [mul_le_of_le_one_right (speed_nonneg (n + 1))
      (g.le_one (‖x - zeroCentre (n + 1) t‖ / lam (n + 1)))]
  calc _ ≤ totalSpeed m * (2 * lam m) :=
        mul_le_mul h1 hx (norm_nonneg _) (totalSpeed_nonneg m)
    _ = 2 * coeff m := by unfold coeff; ring

/-- Levels that vanish at `x` can be left out. -/
lemma approxField_of_vanish (g : Cutoff) {m J : ℕ} (hmJ : m ≤ J) {t : ℝ} {x : Plane}
    (h : ∀ n, m < n → n ≤ J → zeroVortex g n (x - zeroCentre n t) = 0) :
    approxField g J t x = approxField g m t x := by
  unfold approxField
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hmJ) fun n hn hn' => ?_).symm
  rw [Finset.mem_Icc] at hn hn'
  exact h n (by omega) hn.2

lemma limitField_of_vanish (g : Cutoff) {m : ℕ} {t : ℝ} {x : Plane}
    (h : ∀ n, m < n → zeroVortex g n (x - zeroCentre n t) = 0) :
    limitField g t x = approxField g m t x := by
  unfold limitField approxField
  rw [tsum_eq_sum (s := Finset.range m) fun n hn => h (n + 1) (by simpa using hn),
    Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun n => zeroVortex g n (x - zeroCentre n t)) 0 m 1]
  rfl

/-- Outside the disc of level `J + 1` the limit field and the approximation agree. -/
theorem limitField_eq_approxField (g : Cutoff) {J : ℕ} {t : ℝ} {x : Plane}
    (hx : 2 * lam (J + 1) < ‖x - zeroCentre (J + 1) t‖) :
    limitField g t x = approxField g J t x :=
  limitField_of_vanish g fun _ hn => zeroVortex_of_outside g (outside_of_outside (by omega) hn hx)

/-- **Lemma 6.1** for the limit field. -/
theorem limitField_shell (g : Cutoff) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} {x : Plane}
    (hx : ‖x - zeroCentre m t‖ ≤ 2 * lam m)
    (hx' : 2 * lam (m + 1) < ‖x - zeroCentre (m + 1) t‖) :
    ‖limitField g t x - partialVelocity (m - 1) t‖ ≤ 2 * coeff m := by
  rw [limitField_eq_approxField g hx']; exact approxField_same g hm hx

/-- **Lemma 6.1** for the approximations. -/
theorem approxField_shell (g : Cutoff) {J m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ J) {t : ℝ} {x : Plane}
    (hx : ‖x - zeroCentre m t‖ ≤ 2 * lam m)
    (hx' : m < J → 2 * lam (m + 1) < ‖x - zeroCentre (m + 1) t‖) :
    ‖approxField g J t x - partialVelocity (m - 1) t‖ ≤ 2 * coeff m := by
  rw [approxField_of_vanish g hmJ fun n hn hnJ =>
    zeroVortex_of_outside g (outside_of_outside (by omega) hn (hx' (by omega)))]
  exact approxField_same g hm hx

/-- The disc of radius `λ_m/2` about `Y_m` lies outside the disc of level `m + 1`. -/
theorem half_disc_outside {m : ℕ} (hm : 1 ≤ m) {t : ℝ} {x : Plane}
    (hx : ‖x - zeroCentre m t‖ ≤ 1 / 2 * lam m) :
    2 * lam (m + 1) < ‖x - zeroCentre (m + 1) t‖ := by
  have h1 : ‖zeroCentre (m + 1) t - zeroCentre m t‖ = lam m := by
    rw [zeroCentre_sub hm (Nat.le_succ m), Nat.succ_eq_add_one, Nat.Ico_succ_singleton,
      Finset.sum_singleton, norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg (lam_pos m).le]
  have h2 : ‖zeroCentre (m + 1) t - zeroCentre m t‖
      ≤ ‖x - zeroCentre m t‖ + ‖x - zeroCentre (m + 1) t‖ := by
    rw [show zeroCentre (m + 1) t - zeroCentre m t
      = (x - zeroCentre m t) - (x - zeroCentre (m + 1) t) by abel]
    exact norm_sub_le _ _
  rw [lam_succ]; linarith [lam_pos m]

/-- The value at the centre of level `m`. -/
theorem approxField_centre (g : Cutoff) {J m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ J) (t : ℝ) :
    approxField g J t (zeroCentre m t) = partialVelocity (m - 1) t := by
  have h0 : ‖zeroCentre m t - zeroCentre m t‖ ≤ 1 / 2 * lam m := by
    rw [sub_self, norm_zero]; linarith [lam_pos m]
  rw [approxField_of_vanish g hmJ fun n hn _ =>
    zeroVortex_of_outside g (outside_of_outside (by omega) hn (half_disc_outside hm h0)),
    approxField_eq g hm (h0.trans (by linarith [lam_pos m]))]
  simp

/-! ### Smoothness and measurability -/

lemma contDiff_zeroVortex (g : Cutoff) (m : ℕ) : ContDiff ℝ ∞ (zeroVortex g m) :=
  contDiff_scaledVortex g _ (lam_pos m)

lemma contDiff_approxField_joint (g : Cutoff) (J : ℕ) :
    ContDiff ℝ ∞ fun z : ℝ × Plane => approxField g J z.1 z.2 := by
  unfold approxField
  exact ContDiff.sum fun m _ => (contDiff_zeroVortex g m).comp
    (contDiff_snd.sub ((contDiff_zeroCentre m).comp contDiff_fst))

lemma contDiff_approxField (g : Cutoff) (J : ℕ) (t : ℝ) : ContDiff ℝ ∞ (approxField g J t) :=
  contDiff_slice (contDiff_approxField_joint g J) t

/-- Away from `Y_∞(t)` the approximations are eventually equal to the limit field. -/
lemma tendsto_approxField_apply (g : Cutoff) {t : ℝ} {x : Plane} (hx : x ≠ limitCentre t) :
    Tendsto (fun J => approxField g J t x) atTop (𝓝 (limitField g t x)) := by
  have h0 : 0 < ‖x - limitCentre t‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have h1 : Tendsto (fun n => 25 / 8 * lam n) atTop (𝓝 0) := by
    have : lam = fun m : ℕ => (1 / 9 : ℝ) ^ m := by funext m; unfold lam; rw [one_div, inv_pow]
    rw [this]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (25 / 8)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_lt_const h0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with J hJ
  exact limitField_of_vanish g fun n hn => zeroVortex_eq_zero g (by omega) (hN n (by omega))

lemma ae_ne_limitCentre (t : ℝ) : ∀ᵐ x : Plane, x ≠ limitCentre t := by
  simp [ae_iff]

lemma aestronglyMeasurable_limitField (g : Cutoff) (t : ℝ) :
    AEStronglyMeasurable (limitField g t) volume := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun J => (contDiff_approxField g J t).continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_ne_limitCentre t] with x hx using tendsto_approxField_apply g hx

end NestedVortices
