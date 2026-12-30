-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Defs

/-!
# Lemma 6.3: lacunary series with real frequencies
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

open ProbabilityTheory ComplexConjugate

/-! ### Trigonometric sums in the mean square -/

/-- A finite sum of oscillations. -/
def lacSum {ι : Type*} (A : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ a ∈ A, c a * Complex.exp (ξ a * t * Complex.I)

lemma continuous_lacSum {ι : Type*} (A : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) :
    Continuous (lacSum A c ξ) := by
  unfold lacSum; fun_prop

lemma norm_lacSum_le {ι : Type*} (A : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) :
    ‖lacSum A c ξ t‖ ≤ ∑ a ∈ A, ‖c a‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma integrable_lac_exp (μ : Measure ℝ) [IsFiniteMeasure μ] (ξ : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (ξ * t * Complex.I)) μ := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

lemma lac_mean_square {ι : Type*} (μ : Measure ℝ) [IsFiniteMeasure μ] (A : Finset ι) (c : ι → ℂ)
    (ξ : ι → ℝ) : ((∫ t, ‖lacSum A c ξ t‖ ^ 2 ∂μ : ℝ) : ℂ)
      = ∑ a ∈ A, ∑ b ∈ A, c a * conj (c b) * charFun μ (ξ a - ξ b) := by
  have h1 : ∀ t : ℝ, ((‖lacSum A c ξ t‖ ^ 2 : ℝ) : ℂ)
      = ∑ a ∈ A, ∑ b ∈ A,
        c a * conj (c b) * Complex.exp (((ξ a - ξ b : ℝ) : ℂ) * t * Complex.I) := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', lacSum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [← integral_complex_ofReal]
  simp_rw [h1]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (integrable_lac_exp μ _).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (integrable_lac_exp μ _).const_mul _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, charFun_apply_real]

/-! ### Separated frequencies and the Gaussian measure -/

lemma lac_summable_int : Summable fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2) := by
  have h1 : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  have h2 : Summable fun n : ℤ => if n = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by simp at hn; simp [hn]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  by_cases hn : n = 0
  · simp [hn]
  · have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    simp only [hn, if_false, add_zero]
    exact one_div_le_one_div_of_le this (by linarith)

/-- The Gaussian weights of a separated family have bounded sums. -/
lemma lac_separated_sum {δ : ℝ} (hδ : 0 < δ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ {ι : Type} (A : Finset ι)
    (ξ : ι → ℝ), (∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ |ξ a - ξ b|) → ∀ x : ℝ,
      ∑ b ∈ A, Real.exp (-(x - ξ b) ^ 2 / 2) ≤ S := by
  set D : ℝ := 3 + 4 / δ ^ 2 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D * ∑' n : ℤ, 1 / (1 + (n : ℝ) ^ 2),
    mul_nonneg hD0.le (tsum_nonneg fun n => by positivity), fun {ι} A ξ hsep x => ?_⟩
  classical
  set f : ι → ℤ := fun b => ⌊(ξ b - x) / δ⌋ with hf
  have hinj : Set.InjOn f A := by
    intro a ha b hb hab
    by_contra hne
    have h1 := hsep a ha b hb hne
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor hab
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ, div_lt_one hδ] at h2
    linarith
  have hterm : ∀ b, Real.exp (-(x - ξ b) ^ 2 / 2) ≤ D * (1 / (1 + (f b : ℝ) ^ 2)) := by
    intro b
    set y : ℝ := (ξ b - x) / δ with hy
    have hxy : (x - ξ b) ^ 2 = δ ^ 2 * y ^ 2 := by rw [hy]; field_simp; ring
    have h1 : Real.exp (-(x - ξ b) ^ 2 / 2) ≤ 1 / (1 + δ ^ 2 * y ^ 2 / 2) := by
      rw [show -(x - ξ b) ^ 2 / 2 = -(δ ^ 2 * y ^ 2 / 2) by rw [hxy]; ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (δ ^ 2 * y ^ 2 / 2)])
    have h2 : (f b : ℝ) ^ 2 ≤ 2 * y ^ 2 + 2 := by
      have h3 : (f b : ℝ) ≤ y := Int.floor_le _
      have h4 : y < f b + 1 := Int.lt_floor_add_one _
      nlinarith [sq_nonneg ((f b : ℝ) - 2 * y), sq_nonneg (y - f b), sq_nonneg (y + f b)]
    refine h1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h5 : D * (1 + δ ^ 2 * y ^ 2 / 2) = D + 3 / 2 * δ ^ 2 * y ^ 2 + 2 * y ^ 2 := by
      rw [hD]; field_simp; ring
    rw [h5]
    have h6 : 3 ≤ D := by rw [hD]; linarith [show 0 < 4 / δ ^ 2 by positivity]
    nlinarith [sq_nonneg (δ * y)]
  calc ∑ b ∈ A, Real.exp (-(x - ξ b) ^ 2 / 2) ≤ ∑ b ∈ A, D * (1 / (1 + (f b : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun b _ => hterm b
    _ = D * ∑ n ∈ A.image f, 1 / (1 + (n : ℝ) ^ 2) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (lac_summable_int.sum_le_tsum _ fun n _ => by positivity) hD0.le

/-- The square sum of the Fourier transform of a bounded set over separated frequencies is
bounded. -/
lemma lac_bessel {δ R : ℝ} (hδ : 0 < δ) {E : Set ℝ} (hE : MeasurableSet E)
    (hER : E ⊆ Icc (-R) R) : ∃ S : ℝ, 0 ≤ S ∧ ∀ {ι : Type} (A : Finset ι) (ξ : ι → ℝ),
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ |ξ a - ξ b|) →
        ∑ a ∈ A, ‖charFun (volume.restrict E) (ξ a)‖ ^ 2 ≤ S := by
  obtain ⟨S, hS0, hS⟩ := lac_separated_sum hδ
  have hEfin : volume E < ⊤ := (measure_mono hER).trans_lt (by simp)
  haveI : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hEfin⟩
  set m : ℝ := volume.real E with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  set K : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (R ^ 2 / 2) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨m * K * S, by positivity, fun {ι} A ξ hsep => ?_⟩
  set c : ι → ℂ := fun a => conj (charFun (volume.restrict E) (ξ a)) with hc
  set N : ℝ := ∑ a ∈ A, ‖charFun (volume.restrict E) (ξ a)‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => by positivity
  have hcn : ∀ a, ‖c a‖ = ‖charFun (volume.restrict E) (ξ a)‖ := fun a => by simp [hc]
  -- `N = ∫_E F`
  have h1 : (N : ℂ) = ∫ t in E, lacSum A c ξ t := by
    unfold lacSum
    rw [integral_finsetSum _ fun a _ => (integrable_lac_exp _ _).const_mul _, hN,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, ← charFun_apply_real, hc, Complex.ofReal_pow, ← Complex.conj_mul']
  -- the Gaussian mean square
  have h2 : ∫ t, ‖lacSum A c ξ t‖ ^ 2 ∂(gaussianReal 0 1) ≤ S * N := by
    have h3 := lac_mean_square (gaussianReal 0 1) A c ξ
    have h4 : ∫ t, ‖lacSum A c ξ t‖ ^ 2 ∂(gaussianReal 0 1)
        ≤ ∑ a ∈ A, ∑ b ∈ A, ‖c a‖ * ‖c b‖ * Real.exp (-(ξ a - ξ b) ^ 2 / 2) := by
      have h5 : ‖((∫ t, ‖lacSum A c ξ t‖ ^ 2 ∂(gaussianReal 0 1) : ℝ) : ℂ)‖
          = ∫ t, ‖lacSum A c ξ t‖ ^ 2 ∂(gaussianReal 0 1) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun t => by positivity)]
      rw [← h5, h3]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun b _ => ?_))
      rw [norm_mul, norm_mul, RCLike.norm_conj (c b), charFun_gaussianReal]
      refine le_of_eq ?_
      congr 1
      rw [Complex.norm_exp]; congr 1
      simp [← Complex.ofReal_sub, ← Complex.ofReal_pow]; ring
    refine h4.trans ?_
    have h6 : ∀ a ∈ A, ∀ b ∈ A, ‖c a‖ * ‖c b‖ * Real.exp (-(ξ a - ξ b) ^ 2 / 2)
        ≤ ‖c a‖ ^ 2 / 2 * Real.exp (-(ξ a - ξ b) ^ 2 / 2)
          + ‖c b‖ ^ 2 / 2 * Real.exp (-(ξ b - ξ a) ^ 2 / 2) := by
      intro a _ b _
      rw [show (ξ b - ξ a) ^ 2 = (ξ a - ξ b) ^ 2 by ring, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖c a‖ - ‖c b‖)])
        (Real.exp_pos _).le
    refine (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => h6 a ha b hb).trans ?_
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => ‖c b‖ ^ 2 / 2 * Real.exp (-(ξ b - ξ a) ^ 2 / 2))]
    have h7 : ∑ a ∈ A, ∑ b ∈ A, ‖c a‖ ^ 2 / 2 * Real.exp (-(ξ a - ξ b) ^ 2 / 2) ≤ S * N / 2 := by
      rw [hN, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.mul_sum, ← hcn a]
      nlinarith [hS A ξ hsep (ξ a), sq_nonneg ‖c a‖]
    linarith
  -- comparison with the Lebesgue measure on `E`
  have hint : ∀ μ : Measure ℝ, IsFiniteMeasure μ →
      Integrable (fun t => ‖lacSum A c ξ t‖ ^ 2) μ := by
    intro μ _
    refine Integrable.of_bound (C := (∑ a ∈ A, ‖c a‖) ^ 2)
      ((continuous_lacSum A c ξ).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_lacSum_le A c ξ t) 2
  have h8 : ∫ t in E, ‖lacSum A c ξ t‖ ^ 2 ≤ K * (S * N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hK0.le)
    have hg := hint (gaussianReal 0 1) inferInstance
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    have hg' : Integrable (fun t => K * (gaussianPDFReal 0 1 t • ‖lacSum A c ξ t‖ ^ 2)) volume := by
      refine Integrable.const_mul ?_ K
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hg
      simpa only [toReal_gaussianPDF] using (integrable_withDensity_iff_integrable_smul₀'
        (measurable_gaussianPDF 0 1).aemeasurable (ae_of_all _ fun _ => gaussianPDF_lt_top)).1 hg
    have hiE : IntegrableOn (fun t => ‖lacSum A c ξ t‖ ^ 2) E volume := hint _ this
    refine (setIntegral_mono_on hiE hg'.integrableOn hE fun t ht => ?_).trans
      (setIntegral_le_integral hg' (ae_of_all _ fun t => ?_))
    · have h9 : 1 ≤ K * gaussianPDFReal 0 1 t := by
        have ht' := hER ht
        have h10 : t ^ 2 ≤ R ^ 2 := sq_le_sq' ht'.1 ht'.2
        rw [hK, gaussianPDFReal]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        rw [mul_assoc, ← mul_assoc (Real.exp _), mul_comm (Real.exp _), mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      rw [smul_eq_mul, ← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) h9
    · exact mul_nonneg hK0.le (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity))
  -- Cauchy--Schwarz on `E`
  have h11 : N ^ 2 ≤ m * ∫ t in E, ‖lacSum A c ξ t‖ ^ 2 := by
    have h12 : N ≤ ∫ t in E, ‖lacSum A c ξ t‖ := by
      have : ‖(N : ℂ)‖ = N := by rw [Complex.norm_real, Real.norm_of_nonneg hN0]
      rw [← this, h1]; exact norm_integral_le_integral_norm _
    have hint1 : Integrable (fun t => ‖lacSum A c ξ t‖) (volume.restrict E) :=
      Integrable.of_bound (C := ∑ a ∈ A, ‖c a‖) (continuous_lacSum A c ξ).norm.aestronglyMeasurable
        (ae_of_all _ fun t => by rw [norm_norm]; exact norm_lacSum_le A c ξ t)
    set I : ℝ := ∫ t in E, ‖lacSum A c ξ t‖ with hI
    set Q : ℝ := ∫ t in E, ‖lacSum A c ξ t‖ ^ 2 with hQ
    have hI0 : 0 ≤ I := integral_nonneg fun t => norm_nonneg _
    -- `0 ≤ ∫_E (‖F‖ m - I)² = m² Q - m I²`
    have h13 : 0 ≤ ∫ t in E, (m * ‖lacSum A c ξ t‖ - I) ^ 2 := integral_nonneg fun t => sq_nonneg _
    have h14 : ∫ t in E, (m * ‖lacSum A c ξ t‖ - I) ^ 2 = m ^ 2 * Q - m * I ^ 2 := by
      have : ∀ t, (m * ‖lacSum A c ξ t‖ - I) ^ 2
          = m ^ 2 * ‖lacSum A c ξ t‖ ^ 2 - 2 * m * I * ‖lacSum A c ξ t‖ + I ^ 2 := fun t => by ring
      simp_rw [this]
      have i1 : Integrable (fun t => m ^ 2 * ‖lacSum A c ξ t‖ ^ 2) (volume.restrict E) :=
        (hint _ ‹_›).const_mul _
      have i2 : Integrable (fun t => 2 * m * I * ‖lacSum A c ξ t‖) (volume.restrict E) :=
        hint1.const_mul _
      have i3 : Integrable (fun t => m ^ 2 * ‖lacSum A c ξ t‖ ^ 2 - 2 * m * I * ‖lacSum A c ξ t‖)
        (volume.restrict E) := i1.sub i2
      rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
        integral_const_mul, ← hI, ← hQ, integral_const]
      simp only [measureReal_restrict_apply_univ, smul_eq_mul, ← hm]; ring
    rcases hm0.eq_or_lt with h0 | hmpos
    · have : I = 0 := by
        rw [hI, Measure.restrict_eq_zero.2, integral_zero_measure]
        rw [hm, measureReal_def, eq_comm, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right hEfin.ne
      rw [← h0, zero_mul]; nlinarith
    · rw [h14] at h13
      have : I ^ 2 ≤ m * Q := by
        by_contra hcon
        push Not at hcon
        nlinarith
      exact (pow_le_pow_left₀ hN0 h12 2).trans this
  have h15 : N ^ 2 ≤ m * K * S * N := by
    calc N ^ 2 ≤ m * (K * (S * N)) := h11.trans (mul_le_mul_of_nonneg_left h8 hm0)
      _ = _ := by ring
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-! ### The lacunary series -/

section Lacunary

variable {Γ : ℕ → ℝ}

lemma lac_pos (h0 : 0 < Γ 0) (hΓ : ∀ k, 6 * Γ k ≤ Γ (k + 1)) (k : ℕ) : 0 < Γ k := by
  induction k with
  | zero => exact h0
  | succ n ih => linarith [hΓ n]

lemma lac_six_mul_le (h0 : 0 < Γ 0) (hΓ : ∀ k, 6 * Γ k ≤ Γ (k + 1)) {i j : ℕ} (hij : i < j) :
    6 * Γ i ≤ Γ j := by
  induction j, hij using Nat.le_induction with
  | base => exact hΓ i
  | succ n hn ih => linarith [hΓ n, lac_pos h0 hΓ n]

lemma lac_zero_le (h0 : 0 < Γ 0) (hΓ : ∀ k, 6 * Γ k ≤ Γ (k + 1)) (k : ℕ) : Γ 0 ≤ Γ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact le_rfl
  · linarith [lac_six_mul_le h0 hΓ hk]

/-- The differences of the frequencies are separated. -/
lemma lac_separated (h0 : 0 < Γ 0) (hΓ : ∀ k, 6 * Γ k ≤ Γ (k + 1)) {p q : ℕ × ℕ}
    (hp : p.2 < p.1) (hq : q.2 < q.1) (hne : p ≠ q) :
    Γ 0 ≤ |(Γ p.1 - Γ p.2) - (Γ q.1 - Γ q.2)| := by
  have key : ∀ {p q : ℕ × ℕ}, p.2 < p.1 → q.2 < q.1 → q.1 < p.1 →
      Γ 0 ≤ (Γ p.1 - Γ p.2) - (Γ q.1 - Γ q.2) := by
    intro p q hp hq hlt
    have h1 := lac_six_mul_le h0 hΓ hp
    have h2 := lac_six_mul_le h0 hΓ hlt
    have h3 := lac_pos h0 hΓ q.2
    have h4 := lac_zero_le h0 hΓ q.1
    linarith [lac_pos h0 hΓ q.1]
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · rw [abs_sub_comm]; exact (key hq hp h).trans (le_abs_self _)
  · have h2 : p.2 ≠ q.2 := fun h' => hne (Prod.ext h h')
    rw [h, show Γ q.1 - Γ p.2 - (Γ q.1 - Γ q.2) = Γ q.2 - Γ p.2 by ring]
    rcases lt_or_gt_of_ne h2 with h' | h'
    · have h5 := lac_six_mul_le h0 hΓ h'
      refine le_trans ?_ (le_abs_self _)
      linarith [lac_zero_le h0 hΓ p.2, lac_pos h0 hΓ p.2]
    · have h5 := lac_six_mul_le h0 hΓ h'
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith [lac_zero_le h0 hΓ q.2, lac_pos h0 hΓ q.2]
  · exact (key hp hq h).trans (le_abs_self _)

/-- On a set of positive measure the partial sums cannot be bounded. -/
lemma lac_measure_zero {φ b : ℕ → ℝ} (h0 : 0 < Γ 0) (hΓ : ∀ k, 6 * Γ k ≤ Γ (k + 1))
    (hb : ∀ k, 0 ≤ b k) (hs : ¬ Summable fun k => b k ^ 2) {E : Set ℝ} (hE : MeasurableSet E)
    {R M : ℝ} (hER : E ⊆ Icc (-R) R)
    (hM : ∀ t ∈ E, ∀ n : ℕ, ‖∑ k ∈ Finset.range n,
      (b k : ℂ) * Complex.exp (((φ k + Γ k * t : ℝ) : ℂ) * Complex.I)‖ ≤ M) :
    volume E = 0 := by
  by_contra hne
  have hEfin : volume E < ⊤ := (measure_mono hER).trans_lt (by simp)
  haveI : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hEfin⟩
  set m : ℝ := volume.real E with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hne hEfin.ne
  obtain ⟨S, -, hS⟩ := lac_bessel h0 hE hER
  set G : ℕ × ℕ → ℝ := fun p =>
    if p.2 < p.1 then ‖charFun (volume.restrict E) (Γ p.1 - Γ p.2)‖ ^ 2 else 0 with hG
  have hG0 : ∀ p, 0 ≤ G p := fun p => by rw [hG]; dsimp only; split_ifs <;> positivity
  have hGs : Summable G := by
    refine summable_of_sum_le hG0 (c := S) fun A => ?_
    rw [hG, ← Finset.sum_filter]
    refine hS _ (fun p : ℕ × ℕ => Γ p.1 - Γ p.2) fun p hp q hq hpq => ?_
    exact lac_separated h0 hΓ (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 hpq
  obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.1 hGs (m ^ 2 / 16) (by positivity)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ p ∈ s, p.1 < n₀ :=
    ⟨s.sup Prod.fst + 1, fun p hp => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp)⟩
  -- the block sums
  have key : ∀ n, ∑ k ∈ Finset.Ico n₀ n, b k ^ 2 ≤ 8 * M ^ 2 := by
    intro n
    set A : Finset ℕ := Finset.Ico n₀ n with hA
    set B : ℝ := ∑ k ∈ A, b k ^ 2 with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set c : ℕ → ℂ := fun k => (b k : ℂ) * Complex.exp ((φ k : ℂ) * Complex.I) with hc
    have hcn : ∀ k, ‖c k‖ = b k := fun k => by
      rw [hc]; simp only
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hb k)]
    have hsum : ∀ (A : Finset ℕ) (t : ℝ), lacSum A c Γ t = ∑ k ∈ A,
        (b k : ℂ) * Complex.exp (((φ k + Γ k * t : ℝ) : ℂ) * Complex.I) := by
      intro A t
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc]; simp only
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have h1 : ∀ t ∈ E, ‖lacSum A c Γ t‖ ^ 2 ≤ 4 * M ^ 2 := by
      intro t ht
      have h2 : ‖lacSum A c Γ t‖ ≤ 2 * M := by
        rw [hsum]
        rcases le_or_gt n₀ n with hn | hn
        · rw [hA, Finset.sum_Ico_eq_sub _ hn]
          exact (norm_sub_le _ _).trans (by linarith [hM t ht n, hM t ht n₀])
        · rw [hA, Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
          linarith [(norm_nonneg _).trans (hM t ht 0)]
      calc _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = _ := by ring
    have hint : Integrable (fun t => ‖lacSum A c Γ t‖ ^ 2) (volume.restrict E) := by
      refine Integrable.of_bound (C := (∑ a ∈ A, ‖c a‖) ^ 2)
        ((continuous_lacSum A c Γ).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_lacSum_le A c Γ t) 2
    have h3 : ∫ t in E, ‖lacSum A c Γ t‖ ^ 2 ≤ 4 * M ^ 2 * m := by
      have hiE : IntegrableOn (fun t => ‖lacSum A c Γ t‖ ^ 2) E volume := hint
      have hcE : IntegrableOn (fun _ : ℝ => 4 * M ^ 2) E volume :=
        integrable_const (μ := volume.restrict E) _
      refine (setIntegral_mono_on hiE hcE hE h1).trans ?_
      rw [setIntegral_const, smul_eq_mul, ← hm, mul_comm]
    -- the off-diagonal part
    set H : ℕ → ℕ → ℂ := fun j k =>
      c j * conj (c k) * charFun (volume.restrict E) (Γ j - Γ k) with hH
    have h4 := lac_mean_square (volume.restrict E) A c Γ
    have hdiag : ∀ k, H k k = ((b k ^ 2 * m : ℝ) : ℂ) := by
      intro k
      rw [hH]; simp only
      rw [sub_self, charFun_zero, Complex.mul_conj', hcn, measureReal_restrict_apply_univ]
      push_cast; rfl
    have hsym : ∀ j k, ‖H j k‖ = ‖H k j‖ := by
      intro j k
      rw [hH]; simp only
      rw [norm_mul (c j * _), norm_mul (c j), norm_mul (c k * _), norm_mul (c k),
        RCLike.norm_conj (c k), RCLike.norm_conj (c j), ← neg_sub (Γ k) (Γ j), charFun_neg,
        RCLike.norm_conj, mul_comm ‖c j‖]
    have hoff : ∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), ‖H p.1 p.2‖ ≤ B * (m / 4) := by
      set P := (A ×ˢ A).filter (fun p => p.2 < p.1) with hP
      have h5 : ∀ p : ℕ × ℕ, ‖H p.1 p.2‖
          = (b p.1 * b p.2) * ‖charFun (volume.restrict E) (Γ p.1 - Γ p.2)‖ := fun p => by
        rw [hH]; simp only; rw [norm_mul, norm_mul, RCLike.norm_conj, hcn, hcn]
      have h6 : ∑ p ∈ P, (b p.1 * b p.2) ^ 2 ≤ B ^ 2 := by
        calc _ ≤ ∑ p ∈ A ×ˢ A, (b p.1 * b p.2) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => sq_nonneg _
          _ = B ^ 2 := by
              rw [Finset.sum_product, sq, hB, Finset.sum_mul_sum]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h7 : ∑ p ∈ P, ‖charFun (volume.restrict E) (Γ p.1 - Γ p.2)‖ ^ 2 ≤ (m / 4) ^ 2 := by
        have h8 : ∑ p ∈ P, ‖charFun (volume.restrict E) (Γ p.1 - Γ p.2)‖ ^ 2 = ∑ p ∈ P, G p :=
          Finset.sum_congr rfl fun p hp => by rw [hG]; simp [(Finset.mem_filter.1 hp).2]
        have h9 := hs' P (by
          rw [Finset.disjoint_left]
          intro p hp hps
          have := hn₀ p hps
          rw [hP, Finset.mem_filter, Finset.mem_product, hA, Finset.mem_Ico] at hp
          omega)
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => hG0 p)] at h9
        rw [h8]; linarith [h9.le, show (m / 4) ^ 2 = m ^ 2 / 16 by ring]
      simp_rw [h5]
      have h10 := Finset.sum_mul_sq_le_sq_mul_sq P (fun p => b p.1 * b p.2)
        (fun p => ‖charFun (volume.restrict E) (Γ p.1 - Γ p.2)‖)
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      calc _ ≤ _ := h10
        _ ≤ B ^ 2 * (m / 4) ^ 2 := mul_le_mul h6 h7 (Finset.sum_nonneg fun _ _ => by positivity)
            (sq_nonneg _)
        _ = _ := by ring
    have h11 : B * m ≤ (∫ t in E, ‖lacSum A c Γ t‖ ^ 2) + 2 * (B * (m / 4)) := by
      have hsplit : ∑ a ∈ A, ∑ b ∈ A, H a b = ∑ k ∈ A, H k k
          + (∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), H p.1 p.2
            + ∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), H p.2 p.1) := by
        rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not (A ×ˢ A)
          (fun p => p.1 = p.2)]
        congr 1
        · refine (Finset.sum_bij (fun k _ => (k, k)) ?_ ?_ ?_ ?_).symm
          · intro k hk; simp [hk]
          · intro k _ l _ h; exact (Prod.mk.inj h).1
          · intro p hp
            rw [Finset.mem_filter, Finset.mem_product] at hp
            exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
          · intro k _; rfl
        · rw [← Finset.sum_filter_add_sum_filter_not ((A ×ˢ A).filter fun p => ¬p.1 = p.2)
            (fun p => p.2 < p.1), Finset.filter_filter, Finset.filter_filter]
          congr 1
          · refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
            constructor
            · exact fun h => h.2
            · exact fun h => ⟨h.ne', h⟩
          · refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
            · intro p hp
              rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
              exact ⟨⟨hp.1.2, hp.1.1⟩, by dsimp only; omega⟩
            · intro p _ q _ h
              exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
            · intro p hp
              rw [Finset.mem_filter, Finset.mem_product] at hp
              refine ⟨(p.2, p.1), ?_, rfl⟩
              rw [Finset.mem_filter, Finset.mem_product]
              exact ⟨⟨hp.1.2, hp.1.1⟩, by dsimp only; omega⟩
            · intro p _; rfl
      have hdsum : ∑ k ∈ A, H k k = ((B * m : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl fun k _ => hdiag k, ← Complex.ofReal_sum, hB, Finset.sum_mul]
      set I : ℝ := ∫ t in E, ‖lacSum A c Γ t‖ ^ 2 with hI
      have h12 : ((B * m : ℝ) : ℂ) = (I : ℂ)
          - (∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), H p.1 p.2
            + ∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), H p.2 p.1) := by
        rw [h4, hsplit, hdsum]; ring
      have h13 : ‖((B * m : ℝ) : ℂ)‖ = B * m := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hI0 : ‖(I : ℂ)‖ = I := by
        rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun t => by positivity)]
      have h14 : ‖∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), H p.1 p.2‖ ≤ B * (m / 4) :=
        (norm_sum_le _ _).trans hoff
      have h15 : ‖∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), H p.2 p.1‖ ≤ B * (m / 4) := by
        refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hoff)
        exact Finset.sum_congr rfl fun p _ => hsym p.2 p.1
      calc B * m = ‖((B * m : ℝ) : ℂ)‖ := h13.symm
        _ ≤ ‖(I : ℂ)‖ + (‖∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), H p.1 p.2‖
            + ‖∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), H p.2 p.1‖) := by
            rw [h12]; exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ I + 2 * (B * (m / 4)) := by rw [hI0]; linarith
    have h16 : B * m ≤ 8 * M ^ 2 * m := by nlinarith
    exact le_of_mul_le_mul_right h16 hm0
  apply hs
  refine summable_of_sum_range_le (c := ∑ k ∈ Finset.range n₀, b k ^ 2 + 8 * M ^ 2)
    (fun k => sq_nonneg _) fun n => ?_
  calc ∑ k ∈ Finset.range n, b k ^ 2
      ≤ ∑ k ∈ Finset.range n₀ ∪ Finset.Ico n₀ n, b k ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _
        rw [Finset.mem_range] at hk
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    _ ≤ ∑ k ∈ Finset.range n₀, b k ^ 2 + ∑ k ∈ Finset.Ico n₀ n, b k ^ 2 := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by linarith [key n]

end Lacunary

/-- **Lemma 6.3.** If the frequencies grow at least by the factor six and the coefficients are not
square summable, then the partial sums are unbounded at almost every time. -/
theorem lacunary_unbounded {Γ φ b : ℕ → ℝ} (h0 : 0 < Γ 0) (hΓ : ∀ k, 6 * Γ k ≤ Γ (k + 1))
    (hb : ∀ k, 0 ≤ b k) (hs : ¬ Summable fun k => b k ^ 2) :
    ∀ᵐ t : ℝ, ¬ BddAbove (range fun n : ℕ =>
      ‖∑ k ∈ Finset.range n, (b k : ℂ) * Complex.exp (((φ k + Γ k * t : ℝ) : ℂ) * Complex.I)‖) := by
  set P : ℕ → ℝ → ℂ := fun n t =>
    ∑ k ∈ Finset.range n, (b k : ℂ) * Complex.exp (((φ k + Γ k * t : ℝ) : ℂ) * Complex.I) with hP
  have hcont : ∀ n, Continuous (P n) := fun n => by rw [hP]; fun_prop
  set E : ℕ → Set ℝ := fun M => Icc (-(M : ℝ)) M ∩ ⋂ n, {t | ‖P n t‖ ≤ M} with hE
  have hEm : ∀ M, MeasurableSet (E M) := fun M =>
    measurableSet_Icc.inter (MeasurableSet.iInter fun n =>
      (isClosed_le (hcont n).norm continuous_const).measurableSet)
  have hE0 : ∀ M, volume (E M) = 0 := fun M =>
    lac_measure_zero h0 hΓ hb hs (hEm M) (R := M) (M := M) inter_subset_left
      fun t ht n => mem_iInter.1 ht.2 n
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) (measure_iUnion_null hE0)
  simp only [mem_setOf_eq, not_not] at ht
  obtain ⟨C, hC⟩ := ht
  obtain ⟨M, hM⟩ := exists_nat_ge (max C |t|)
  refine mem_iUnion.2 ⟨M, abs_le.1 ((le_max_right _ _).trans hM), mem_iInter.2 fun n => ?_⟩
  exact (hC ⟨n, rfl⟩).trans ((le_max_left _ _).trans hM)

end NestedVortices
