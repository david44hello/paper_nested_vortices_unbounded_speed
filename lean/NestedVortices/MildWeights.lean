-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Oseen
public import NestedVortices.Series

/-!
# Weighted estimates for mild solutions

The kernel of the integral equation is integrated against weights that grow slower than the
distance. With an exponential factor in time the integral term becomes small, so that a bound of the
solution follows by iteration.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Continuity and boundedness of mild solutions -/

/-- A mild solution is continuous on `[0,∞) × ℝ²`. -/
lemma IsMildSolution.continuousOn {ν : ℝ} {u₀ : Plane → Plane} {u : ℝ → Plane → Plane}
    (h : IsMildSolution ν u₀ u) :
    ContinuousOn (fun z : ℝ × Plane => u z.1 z.2) (Ici (0 : ℝ) ×ˢ univ) := by
  rintro ⟨t, x⟩ ht
  have ht0 : 0 ≤ t := ht.1
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have h1 := Metric.tendstoUniformly_iff.1 (h.continuous t ht0) (ε / 2) (half_pos hε)
  have h2 := Metric.continuousAt_iff'.1
    ((h.mem_space t ht0).uniformContinuous.continuous.continuousAt (x := x)) (ε / 2) (half_pos hε)
  have h3 : ∀ᶠ z : ℝ × Plane in 𝓝[Ici (0 : ℝ) ×ˢ univ] (t, x), z.1 ∈ Ici (0 : ℝ) ∧
      ∀ y, dist (u t y) (u z.1 y) < ε / 2 := by
    have h4 : Tendsto Prod.fst (𝓝[Ici (0 : ℝ) ×ˢ univ] (t, x)) (𝓝[Ici (0 : ℝ)] t) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun z hz => hz.1
    have h6 : ∀ᶠ z : ℝ × Plane in 𝓝[Ici (0 : ℝ) ×ˢ univ] (t, x), z.1 ∈ Ici (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz using hz.1
    exact h6.and (h4.eventually h1)
  have h5 : ∀ᶠ z : ℝ × Plane in 𝓝[Ici (0 : ℝ) ×ˢ univ] (t, x), dist (u t z.2) (u t x) < ε / 2 :=
    (continuous_snd.continuousWithinAt (x := (t, x))).eventually h2
  filter_upwards [h3, h5] with z hz1 hz2
  calc dist (u z.1 z.2) (u t x) ≤ dist (u z.1 z.2) (u t z.2) + dist (u t z.2) (u t x) :=
        dist_triangle _ _ _
    _ < ε := by rw [dist_comm (u z.1 z.2)]; linarith [hz1.2 z.2]

/-- A mild solution is bounded on bounded time intervals. -/
lemma IsMildSolution.exists_bound {ν : ℝ} {u₀ : Plane → Plane} {u : ℝ → Plane → Plane}
    (h : IsMildSolution ν u₀ u) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M := by
  have key : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M := by
    refine (isCompact_Icc (a := (0 : ℝ)) (b := T)).induction_on
      (p := fun s : Set ℝ => ∃ M : ℝ, ∀ t ∈ s, ∀ x, ‖u t x‖ ≤ M) ⟨0, fun t ht => ht.elim⟩
      (fun s s' hs ⟨M, hM⟩ => ⟨M, fun t ht => hM t (hs ht)⟩)
      (fun s s' ⟨M, hM⟩ ⟨M', hM'⟩ => ⟨max M M', fun t ht x => ?_⟩) (fun t ht => ?_)
    · rcases ht with ht | ht
      · exact (hM t ht x).trans (le_max_left _ _)
      · exact (hM' t ht x).trans (le_max_right _ _)
    · obtain ⟨M, hM⟩ := (h.mem_space t ht.1).bounded
      have h1 := Metric.tendstoUniformly_iff.1 (h.continuous t ht.1) 1 one_pos
      refine ⟨{s | ∀ x, dist (u t x) (u s x) < 1}, nhdsWithin_mono t Icc_subset_Ici_self h1,
        M + 1, fun s hs x => ?_⟩
      have h2 := hs x
      rw [dist_comm, dist_eq_norm] at h2
      calc ‖u s x‖ = ‖u t x + (u s x - u t x)‖ := by congr 1; abel
        _ ≤ ‖u t x‖ + ‖u s x - u t x‖ := norm_add_le _ _
        _ ≤ M + 1 := add_le_add (hM x) h2.le
  obtain ⟨M, hM⟩ := key
  exact ⟨max M 0, le_max_right _ _, fun t ht x => (hM t ht x).trans (le_max_left _ _)⟩

lemma mildWeight_norm_le (v : Plane) : ‖v‖ ≤ |v 0| + |v 1| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq]
  have h0 := sq_abs (v 0)
  have h1 := sq_abs (v 1)
  nlinarith only [h0, h1, mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]

/-! ### Integrals of powers over the plane and over time -/

/-- The integral of `(1 + |z|)^{-p}` over the plane. -/
def planeInt (p : ℝ) : ℝ := ∫ z : Plane, (1 + ‖z‖) ^ (-p)

lemma planeInt_nonneg (p : ℝ) : 0 ≤ planeInt p :=
  integral_nonneg fun z => Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg z)) _

lemma mildWeight_integrable {p : ℝ} (hp : 2 < p) :
    Integrable (fun z : Plane => (1 + ‖z‖) ^ (-p)) volume := by
  refine integrable_one_add_norm ?_
  rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin]
  exact_mod_cast hp

lemma mildWeight_integral_inv_smul (F : Plane → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : Plane, F (σ⁻¹ • x) = σ ^ 2 * ∫ x, F x := by
  have h := Measure.integral_comp_smul (volume : Measure Plane) F σ⁻¹
  rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hσ 2), smul_eq_mul] at h
  exact h

lemma mildWeight_dilate {p : ℝ} (hp : 2 < p) {σ : ℝ} (hσ : 0 < σ) (x : Plane) :
    Integrable (fun y : Plane => (1 + ‖σ⁻¹ • (x - y)‖) ^ (-p)) volume ∧
      ∫ y : Plane, (1 + ‖σ⁻¹ • (x - y)‖) ^ (-p) = σ ^ 2 * planeInt p := by
  have hi : Integrable (fun z : Plane => (1 + ‖σ⁻¹ • z‖) ^ (-p)) volume :=
    (mildWeight_integrable hp).comp_smul (inv_ne_zero hσ.ne')
  refine ⟨hi.comp_sub_left x, ?_⟩
  rw [integral_sub_left_eq_self (fun z : Plane => (1 + ‖σ⁻¹ • z‖) ^ (-p)) volume x]
  exact mildWeight_integral_inv_smul (fun z => (1 + ‖z‖) ^ (-p)) hσ

lemma mildWeight_add_eq {σ : ℝ} (hσ : 0 < σ) (z : Plane) :
    ‖z‖ + σ = σ * (1 + ‖σ⁻¹ • z‖) := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hσ).le, mul_add, mul_one, ← mul_assoc,
    mul_inv_cancel₀ hσ.ne', one_mul, add_comm]

lemma mildWeight_rpow_eq {σ : ℝ} (hσ : 0 < σ) (z : Plane) (p : ℝ) :
    (‖z‖ + σ) ^ (-p) = σ ^ (-p) * (1 + ‖σ⁻¹ • z‖) ^ (-p) := by
  rw [mildWeight_add_eq hσ z,
    Real.mul_rpow hσ.le (add_nonneg zero_le_one (norm_nonneg _))]

lemma mildWeight_one_add_le {σ s : ℝ} (hσ : 0 < σ) (hs : σ ≤ s) (z : Plane) :
    1 + ‖z‖ ≤ (1 + s) * (1 + ‖σ⁻¹ • z‖) := by
  have h1 := mildWeight_add_eq hσ z
  have h2 := norm_nonneg (σ⁻¹ • z)
  have h3 : σ * (1 + ‖σ⁻¹ • z‖) ≤ s * (1 + ‖σ⁻¹ • z‖) :=
    mul_le_mul_of_nonneg_right hs (by linarith only [h2])
  linarith only [h1, h2, h3, hσ]

/-- The kernel bound times the weight. -/
lemma mildWeight_kernel_le {σ s : ℝ} (hσ : 0 < σ) (hs : σ ≤ s) (z : Plane) :
    (‖z‖ + σ) ^ (-3 : ℝ) * (1 + ‖z‖) ^ (3 / 4 : ℝ)
      ≤ (1 + s) * σ ^ (-3 : ℝ) * (1 + ‖σ⁻¹ • z‖) ^ (-(9 / 4) : ℝ) := by
  have hs0 : 0 < s := hσ.trans_le hs
  have hq : 0 < 1 + ‖σ⁻¹ • z‖ := by positivity
  have h1 : (1 + ‖z‖) ^ (3 / 4 : ℝ) ≤ (1 + s) * (1 + ‖σ⁻¹ • z‖) ^ (3 / 4 : ℝ) := by
    calc (1 + ‖z‖) ^ (3 / 4 : ℝ) ≤ ((1 + s) * (1 + ‖σ⁻¹ • z‖)) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (mildWeight_one_add_le hσ hs z) (by norm_num)
      _ = (1 + s) ^ (3 / 4 : ℝ) * (1 + ‖σ⁻¹ • z‖) ^ (3 / 4 : ℝ) :=
          Real.mul_rpow (by positivity) hq.le
      _ ≤ (1 + s) * (1 + ‖σ⁻¹ • z‖) ^ (3 / 4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (1 + s) ^ (3 / 4 : ℝ) ≤ (1 + s) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hs0]) (by norm_num)
            _ = 1 + s := Real.rpow_one _
  have h2 : (1 + ‖σ⁻¹ • z‖) ^ (-3 : ℝ) * (1 + ‖σ⁻¹ • z‖) ^ (3 / 4 : ℝ)
      = (1 + ‖σ⁻¹ • z‖) ^ (-(9 / 4) : ℝ) := by
    rw [← Real.rpow_add hq]
    norm_num
  rw [mildWeight_rpow_eq hσ z 3]
  calc σ ^ (-3 : ℝ) * (1 + ‖σ⁻¹ • z‖) ^ (-3 : ℝ) * (1 + ‖z‖) ^ (3 / 4 : ℝ)
      ≤ σ ^ (-3 : ℝ) * (1 + ‖σ⁻¹ • z‖) ^ (-3 : ℝ)
        * ((1 + s) * (1 + ‖σ⁻¹ • z‖) ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + s) * σ ^ (-3 : ℝ)
        * ((1 + ‖σ⁻¹ • z‖) ^ (-3 : ℝ) * (1 + ‖σ⁻¹ • z‖) ^ (3 / 4 : ℝ)) := by ring
    _ = _ := by rw [h2]

/-- A singular power of the remaining time with an exponential factor. -/
lemma mildWeight_time {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) (t : ℝ) :
    IntegrableOn (fun s => (t - s) ^ (a - 1) * Real.exp (-(κ * (t - s)))) (Ioo 0 t) volume ∧
      ∫ s in Ioo 0 t, (t - s) ^ (a - 1) * Real.exp (-(κ * (t - s)))
        ≤ (1 / κ) ^ a * Real.Gamma a := by
  let ψ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun r => r ^ (a - 1) * Real.exp (-(κ * r))
  have hval : ∫ r, ψ r = (1 / κ) ^ a * Real.Gamma a := by
    simp only [ψ]
    rw [integral_indicator measurableSet_Ioi, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hκ]
  have hpos : 0 < (1 / κ) ^ a * Real.Gamma a :=
    mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hκ) a) (Real.Gamma_pos_of_pos ha)
  have hψ : Integrable ψ volume := by
    by_contra hn
    rw [integral_undef hn] at hval
    exact hpos.ne hval
  have hψ0 : ∀ r, 0 ≤ ψ r := fun r => indicator_nonneg
    (fun r hr => mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le) r
  have h1 : Integrable (fun s => ψ (t - s)) volume := hψ.comp_sub_left t
  have he : EqOn (fun s => ψ (t - s)) (fun s => (t - s) ^ (a - 1) * Real.exp (-(κ * (t - s))))
      (Ioo 0 t) := fun s hs => indicator_of_mem (mem_Ioi.2 (sub_pos.2 hs.2)) _
  refine ⟨h1.integrableOn.congr_fun he measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo he, ← hval,
    ← integral_sub_left_eq_self ψ volume t]
  exact setIntegral_le_integral h1 (ae_of_all _ fun s => hψ0 _)

/-! ### The two terms of the integral equation -/

/-- The integral term is small in a weighted norm with an exponential factor in time. -/
lemma mildWeight_duhamel {ν T N : ℝ} (hν : 0 < ν) (hN : 0 ≤ N) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ wt : Plane → ℝ, (∀ y, 0 ≤ wt y) →
      (∀ x y, wt y ≤ wt x * (1 + ‖x - y‖) ^ (3 / 4 : ℝ)) →
      ∀ t ∈ Ioc 0 T, ∀ (x : Plane) (S : ℝ) (F : ℝ → Plane → ℝ), 0 ≤ S →
        (∀ s ∈ Ioo 0 t, ∀ y, |F s y| ≤ N * (‖x - y‖ + Real.sqrt (ν * (t - s))) ^ (-3 : ℝ)
          * (S * Real.exp (κ * s) * wt y)) →
        |∫ s in Ioo 0 t, ∫ y, F s y| ≤ S / 4 * Real.exp (κ * t) * wt x := by
  let W : ℝ := Real.sqrt (ν * T)
  let I : ℝ := planeInt (9 / 4)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hI : 0 ≤ I := planeInt_nonneg _
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  let Q : ℝ := N * (1 + W) * I * (Real.sqrt ν)⁻¹
  have hQ : 0 ≤ Q := by positivity
  let G : ℝ := Real.Gamma (1 / 2)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by norm_num)
  let q : ℝ := 4 * (Q * G) + 1
  have hq : 0 < q := by positivity
  refine ⟨q ^ 2, pow_pos hq 2, fun wt hwt hsub t ht x S F hS hF => ?_⟩
  let κ : ℝ := q ^ 2
  have hκ : 0 < κ := pow_pos hq 2
  obtain ⟨hti, htle⟩ := mildWeight_time (a := 1 / 2) (by norm_num) hκ t
  have hinner : ∀ s ∈ Ioo 0 t, ‖∫ y, F s y‖
      ≤ Q * S * wt x * Real.exp (κ * t)
        * ((t - s) ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(κ * (t - s)))) := by
    intro s hs
    have hts : 0 < t - s := sub_pos.2 hs.2
    let σ : ℝ := Real.sqrt (ν * (t - s))
    have hσ : 0 < σ := Real.sqrt_pos.2 (mul_pos hν hts)
    have hσW : σ ≤ W := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (by linarith only [hs.1, ht.2]) hν.le)
    obtain ⟨hdi, hdv⟩ := mildWeight_dilate (p := 9 / 4) (by norm_num) hσ x
    have hpt : ∀ y, ‖F s y‖ ≤ N * (S * Real.exp (κ * s)) * wt x * ((1 + W) * σ ^ (-3 : ℝ))
        * (1 + ‖σ⁻¹ • (x - y)‖) ^ (-(9 / 4) : ℝ) := by
      intro y
      rw [Real.norm_eq_abs]
      have h1 : 0 ≤ (‖x - y‖ + σ) ^ (-3 : ℝ) := Real.rpow_nonneg (by positivity) _
      calc |F s y| ≤ N * (‖x - y‖ + σ) ^ (-3 : ℝ) * (S * Real.exp (κ * s) * wt y) := hF s hs y
        _ ≤ N * (‖x - y‖ + σ) ^ (-3 : ℝ)
            * (S * Real.exp (κ * s) * (wt x * (1 + ‖x - y‖) ^ (3 / 4 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsub x y) ?_)
              (mul_nonneg hN h1)
            exact mul_nonneg hS (Real.exp_pos _).le
        _ = N * (S * Real.exp (κ * s)) * wt x
            * ((‖x - y‖ + σ) ^ (-3 : ℝ) * (1 + ‖x - y‖) ^ (3 / 4 : ℝ)) := by ring
        _ ≤ N * (S * Real.exp (κ * s)) * wt x
            * ((1 + W) * σ ^ (-3 : ℝ) * (1 + ‖σ⁻¹ • (x - y)‖) ^ (-(9 / 4) : ℝ)) :=
            mul_le_mul_of_nonneg_left (mildWeight_kernel_le hσ hσW (x - y))
              (mul_nonneg (mul_nonneg hN (mul_nonneg hS (Real.exp_pos _).le)) (hwt x))
        _ = _ := by ring
    have h1 := norm_integral_le_of_norm_le (hdi.const_mul _) (ae_of_all _ hpt)
    rw [integral_const_mul, hdv] at h1
    refine h1.trans (le_of_eq ?_)
    have h2 : σ ^ (-3 : ℝ) * σ ^ 2 = σ⁻¹ := by
      rw [← Real.rpow_natCast σ 2, ← Real.rpow_add hσ, ← Real.rpow_neg_one]
      norm_num
    have h3 : σ⁻¹ = (Real.sqrt ν)⁻¹ * (t - s) ^ ((1 : ℝ) / 2 - 1) := by
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hts.le,
        ← Real.sqrt_eq_rpow, ← mul_inv]
      congr 1
      exact Real.sqrt_mul hν.le _
    have h4 : Real.exp (κ * s) = Real.exp (κ * t) * Real.exp (-(κ * (t - s))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc N * (S * Real.exp (κ * s)) * wt x * ((1 + W) * σ ^ (-3 : ℝ)) * (σ ^ 2 * planeInt (9 / 4))
        = N * (S * Real.exp (κ * s)) * wt x * (1 + W) * I * (σ ^ (-3 : ℝ) * σ ^ 2) := by
          simp only [I]
          ring
      _ = _ := by
          rw [h2, h3, h4]
          simp only [Q]
          ring
  have h1 := norm_integral_le_of_norm_le (hti.const_mul (Q * S * wt x * Real.exp (κ * t)))
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hinner))
  rw [integral_const_mul, Real.norm_eq_abs] at h1
  have hc : 0 ≤ Q * S * wt x * Real.exp (κ * t) :=
    mul_nonneg (mul_nonneg (mul_nonneg hQ hS) (hwt x)) (Real.exp_pos _).le
  refine h1.trans ((mul_le_mul_of_nonneg_left htle hc).trans ?_)
  have h2 : (1 / κ) ^ ((1 : ℝ) / 2) = 1 / q := by
    rw [← Real.sqrt_eq_rpow]
    simp only [κ]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hq.le]
  have h3 : Q * (1 / q * G) ≤ 1 / 4 := by
    rw [show Q * (1 / q * G) = Q * G / q by ring, div_le_iff₀ hq]
    simp only [q]
    linarith only
  rw [h2]
  calc Q * S * wt x * Real.exp (κ * t) * (1 / q * Real.Gamma (1 / 2))
      = Q * (1 / q * G) * (S * Real.exp (κ * t) * wt x) := by
        simp only [G]
        ring
    _ ≤ 1 / 4 * (S * Real.exp (κ * t) * wt x) :=
        mul_le_mul_of_nonneg_right h3 (mul_nonneg (mul_nonneg hS (Real.exp_pos _).le) (hwt x))
    _ = S / 4 * Real.exp (κ * t) * wt x := by ring

/-- The heat term in a weighted norm. -/
lemma mildWeight_heat {ν : ℝ} (hν : 0 < ν) (T : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ wt : Plane → ℝ, (∀ y, 0 ≤ wt y) →
      (∀ x y, wt y ≤ wt x * (1 + ‖x - y‖) ^ (5 / 4 : ℝ)) →
      ∀ t ∈ Ioc 0 T, ∀ (x : Plane) (f : Plane → ℝ) (A : ℝ), 0 ≤ A → (∀ y, |f y| ≤ A * wt y) →
        |∫ y, heatKernel (ν * t) (x - y) * f y| ≤ H * A * wt x := by
  obtain ⟨C, hC0, hC⟩ := oseen_exists_unit_decay
  let W : ℝ := Real.sqrt (ν * T)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  let I : ℝ := planeInt (11 / 4)
  have hI : 0 ≤ I := planeInt_nonneg _
  refine ⟨C * (1 + W) ^ 2 * I + 1, le_add_of_nonneg_left (by positivity),
    fun wt hwt hsub t ht x f A hA hf => ?_⟩
  have hs : 0 < ν * t := mul_pos hν ht.1
  let σ : ℝ := Real.sqrt (ν * t)
  have hσ : 0 < σ := Real.sqrt_pos.2 hs
  have hσW : σ ≤ W := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.2 hν.le)
  have hσ2 : σ ^ 2 = ν * t := Real.sq_sqrt hs.le
  obtain ⟨hdi, hdv⟩ := mildWeight_dilate (p := 11 / 4) (by norm_num) hσ x
  have hker : ∀ z : Plane, heatKernel (ν * t) z * (1 + ‖z‖) ^ (5 / 4 : ℝ)
      ≤ C * (1 + W) ^ 2 * (σ ^ 2)⁻¹ * (1 + ‖σ⁻¹ • z‖) ^ (-(11 / 4) : ℝ) := by
    intro z
    have hq : 0 < 1 + ‖σ⁻¹ • z‖ := by positivity
    have h1 : heatKernel (ν * t) z = (σ ^ 2)⁻¹ * heatKernel 1 (σ⁻¹ • z) := by
      rw [oseen_heatKernel_eq hs, hσ2]
      rfl
    have h2 : heatKernel 1 (σ⁻¹ • z) ≤ C * (1 + ‖σ⁻¹ • z‖) ^ (-4 : ℝ) := by
      have h3 := hC 0 (by norm_num) (σ⁻¹ • z)
      rw [norm_iteratedFDeriv_zero] at h3
      refine (le_abs_self _).trans (h3.trans (le_of_eq ?_))
      rw [Real.rpow_neg hq.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : (1 + ‖z‖) ^ (5 / 4 : ℝ) ≤ (1 + W) ^ 2 * (1 + ‖σ⁻¹ • z‖) ^ (5 / 4 : ℝ) := by
      calc (1 + ‖z‖) ^ (5 / 4 : ℝ) ≤ ((1 + W) * (1 + ‖σ⁻¹ • z‖)) ^ (5 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (mildWeight_one_add_le hσ hσW z) (by norm_num)
        _ = (1 + W) ^ (5 / 4 : ℝ) * (1 + ‖σ⁻¹ • z‖) ^ (5 / 4 : ℝ) :=
            Real.mul_rpow (by positivity) hq.le
        _ ≤ (1 + W) ^ 2 * (1 + ‖σ⁻¹ • z‖) ^ (5 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← Real.rpow_natCast (1 + W) 2]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hW]) (by norm_num)
    have h4 : (1 + ‖σ⁻¹ • z‖) ^ (-4 : ℝ) * (1 + ‖σ⁻¹ • z‖) ^ (5 / 4 : ℝ)
        = (1 + ‖σ⁻¹ • z‖) ^ (-(11 / 4) : ℝ) := by
      rw [← Real.rpow_add hq]
      norm_num
    rw [h1]
    calc (σ ^ 2)⁻¹ * heatKernel 1 (σ⁻¹ • z) * (1 + ‖z‖) ^ (5 / 4 : ℝ)
        ≤ (σ ^ 2)⁻¹ * (C * (1 + ‖σ⁻¹ • z‖) ^ (-4 : ℝ))
          * ((1 + W) ^ 2 * (1 + ‖σ⁻¹ • z‖) ^ (5 / 4 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 (by positivity)
            (by positivity)
      _ = C * (1 + W) ^ 2 * (σ ^ 2)⁻¹
          * ((1 + ‖σ⁻¹ • z‖) ^ (-4 : ℝ) * (1 + ‖σ⁻¹ • z‖) ^ (5 / 4 : ℝ)) := by ring
      _ = _ := by rw [h4]
  have hpt : ∀ y, ‖heatKernel (ν * t) (x - y) * f y‖
      ≤ A * wt x * (C * (1 + W) ^ 2 * (σ ^ 2)⁻¹) * (1 + ‖σ⁻¹ • (x - y)‖) ^ (-(11 / 4) : ℝ) := by
    intro y
    have h0 := heatKernel_nonneg hs (x - y)
    rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
    calc heatKernel (ν * t) (x - y) * |f y|
        ≤ heatKernel (ν * t) (x - y) * (A * (wt x * (1 + ‖x - y‖) ^ (5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            ((hf y).trans (mul_le_mul_of_nonneg_left (hsub x y) hA)) h0
      _ = A * wt x * (heatKernel (ν * t) (x - y) * (1 + ‖x - y‖) ^ (5 / 4 : ℝ)) := by ring
      _ ≤ A * wt x * (C * (1 + W) ^ 2 * (σ ^ 2)⁻¹ * (1 + ‖σ⁻¹ • (x - y)‖) ^ (-(11 / 4) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hker (x - y)) (mul_nonneg hA (hwt x))
      _ = _ := by ring
  have h1 := norm_integral_le_of_norm_le (hdi.const_mul _) (ae_of_all _ hpt)
  rw [integral_const_mul, hdv, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have h2 : (σ ^ 2)⁻¹ * σ ^ 2 = 1 := inv_mul_cancel₀ (pow_pos hσ 2).ne'
  calc A * wt x * (C * (1 + W) ^ 2 * (σ ^ 2)⁻¹) * (σ ^ 2 * planeInt (11 / 4))
      = A * wt x * (C * (1 + W) ^ 2 * I) * ((σ ^ 2)⁻¹ * σ ^ 2) := by
        simp only [I]
        ring
    _ = C * (1 + W) ^ 2 * I * (A * wt x) := by rw [h2]; ring
    _ ≤ (C * (1 + W) ^ 2 * I + 1) * (A * wt x) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hA (hwt x))
    _ = _ := by ring

/-- The iteration that replaces a supremum over time and space. -/
lemma mildWeight_iterate {D : ℝ → Plane → ℝ} {wt : Plane → ℝ} {κ A S₀ T : ℝ} (hA : 0 ≤ A)
    (hS₀ : 0 ≤ S₀) (hwt : ∀ y, 0 ≤ wt y)
    (h0 : ∀ t ∈ Icc 0 T, ∀ x, D t x ≤ S₀ * Real.exp (κ * t) * wt x)
    (hstep : ∀ S : ℝ, 0 ≤ S → (∀ t ∈ Icc 0 T, ∀ x, D t x ≤ S * Real.exp (κ * t) * wt x) →
      ∀ t ∈ Icc 0 T, ∀ x, D t x ≤ (A + S / 2) * Real.exp (κ * t) * wt x) :
    ∀ t ∈ Icc 0 T, ∀ x, D t x ≤ 2 * A * Real.exp (κ * t) * wt x := by
  have hn : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ x,
      D t x ≤ (2 * A + S₀ * (1 / 2) ^ n) * Real.exp (κ * t) * wt x := by
    intro n
    induction n with
    | zero =>
      intro t ht x
      refine (h0 t ht x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (Real.exp_pos _).le) (hwt x))
      rw [pow_zero, mul_one]
      exact le_add_of_nonneg_left (by positivity)
    | succ n ih =>
      intro t ht x
      have h1 := hstep _ (by positivity) ih t ht x
      refine h1.trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  intro t ht x
  have hlim : Tendsto (fun n : ℕ => (2 * A + S₀ * (1 / 2) ^ n) * Real.exp (κ * t) * wt x) atTop
      (𝓝 ((2 * A + S₀ * 0) * Real.exp (κ * t) * wt x)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
      (1 / 2 : ℝ) < 1)).const_mul S₀).const_add (2 * A)).mul_const _).mul_const _
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => hn n t ht x

/-- The sum over the components of the kernel and of a tensor. -/
lemma mildWeight_tensor_le {C : ℝ} (hC : ∀ (j k l : Fin 2) (t : ℝ), 0 < t → ∀ x : Plane,
    |oseenKernel j k l t x| ≤ C * (‖x‖ + Real.sqrt t) ^ (-3 : ℝ)) (j : Fin 2) {τ : ℝ}
    (hτ : 0 < τ) (z : Plane) {a : Fin 2 → Fin 2 → ℝ} {m : ℝ} (ha : ∀ k l, |a k l| ≤ m) :
    |∑ k, ∑ l, oseenKernel j k l τ z * a k l|
      ≤ 4 * C * (‖z‖ + Real.sqrt τ) ^ (-3 : ℝ) * m := by
  have h1 : ∀ k l, |oseenKernel j k l τ z * a k l| ≤ C * (‖z‖ + Real.sqrt τ) ^ (-3 : ℝ) * m := by
    intro k l
    rw [abs_mul]
    have h2 := hC j k l τ hτ z
    exact mul_le_mul h2 (ha k l) (abs_nonneg _) ((abs_nonneg _).trans h2)
  calc |∑ k, ∑ l, oseenKernel j k l τ z * a k l|
      ≤ ∑ k, |∑ l, oseenKernel j k l τ z * a k l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 2, ∑ l : Fin 2, C * (‖z‖ + Real.sqrt τ) ^ (-3 : ℝ) * m :=
        Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun l _ => h1 k l)
    _ = 4 * C * (‖z‖ + Real.sqrt τ) ^ (-3 : ℝ) * m := by
        simp only [Fin.sum_univ_two]
        ring

end NestedVortices
