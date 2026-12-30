-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Potential
public import NestedVortices.UniquenessDefs

/-!
# The difference of two canonical pressures
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

private lemma uniqueness_coord (a : Plane) (i : Fin 2) : |a i| ≤ ‖a‖ := by
  have h : |a i| ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [sq_abs, norm_sq_eq]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  exact le_of_sq_le_sq h (norm_nonneg _)

private lemma uniqueness_tensor {a b : Plane} {M : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (i j : Fin 2) :
    |a i * a j - b i * b j| ≤ 2 * M * ‖a - b‖ := by
  have hai := (uniqueness_coord a i).trans ha
  have hbj := (uniqueness_coord b j).trans hb
  have hdi : |a i - b i| ≤ ‖a - b‖ := uniqueness_coord (a - b) i
  have hdj : |a j - b j| ≤ ‖a - b‖ := uniqueness_coord (a - b) j
  have hM := (norm_nonneg a).trans ha
  rw [show a i * a j - b i * b j =
    a i * (a j - b j) + (a i - b i) * b j by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ M * ‖a - b‖ + ‖a - b‖ * M :=
      add_le_add (mul_le_mul hai hdj (abs_nonneg _) hM)
        (mul_le_mul hdi hbj (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private lemma uniqueness_young {r s w A : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w)
    (h : 1 ≤ w ∨ s ≤ A * w) :
    2 * r * s ≤ w * r ^ 2 + s ^ 2 + A ^ 2 * w := by
  rcases h with h | h
  · nlinarith [sq_nonneg (r - s),
      mul_le_mul_of_nonneg_right h (sq_nonneg r),
      mul_nonneg (sq_nonneg A) hw]
  · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * r by positivity)
    nlinarith [mul_nonneg hw (sq_nonneg (r - A)), sq_nonneg s]

private lemma uniqueness_tensor_integrable {a : Plane → Plane} {M : ℝ}
    (hM : 0 ≤ M) (ha : AEStronglyMeasurable a volume)
    (hba : ∀ᵐ x, ‖a x‖ ≤ M) (i j : Fin 2)
    {H : Plane → ℝ} (hH : Integrable H volume) :
    Integrable (fun x => a x i * a x j * H x) volume := by
  have hm (k : Fin 2) :
      AEStronglyMeasurable (fun x => a x k) volume :=
    (show Continuous (fun y : Plane => y k) by fun_prop).comp_aestronglyMeasurable ha
  refine (hH.norm.const_mul (M * M)).mono'
    (((hm i).mul (hm j)).mul hH.aestronglyMeasurable) ?_
  filter_upwards [hba] with x hx
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ((uniqueness_coord (a x) i).trans hx)
      ((uniqueness_coord (a x) j).trans hx) (abs_nonneg _) hM)
    (abs_nonneg _)

private lemma uniqueness_weighted_integrable
    {a b : Plane → Plane} {M : ℝ}
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (hba : ∀ᵐ x, ‖a x‖ ≤ M) (hbb : ∀ᵐ x, ‖b x‖ ≤ M)
    {w : Plane → ℝ} (hw : Integrable w volume) (hw0 : ∀ x, 0 ≤ w x) :
    Integrable (fun x => w x * ‖a x - b x‖ ^ 2) volume := by
  have hm : AEStronglyMeasurable (fun x => ‖a x - b x‖ ^ 2) volume := (ha.sub hb).norm.pow 2
  refine (hw.mul_const ((M + M) ^ 2)).mono'
    (hw.aestronglyMeasurable.mul hm) ?_
  filter_upwards [hba, hbb] with x hax hbx
  have hd := (norm_sub_le (a x) (b x)).trans (add_le_add hax hbx)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 x) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (hw0 x)

private lemma uniqueness_square_integrable
    {H : Plane → ℝ} {z : Plane} {A : ℝ}
    (hc : Continuous H) (hi : Integrable H volume)
    (hfar : ∀ x, 4 ≤ ‖x - z‖ → |H x| ≤ A) :
    Integrable (fun x => H x ^ 2) volume := by
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall z 4).exists_bound_of_continuousOn hc.continuousOn
  have hbound (x : Plane) : ‖H x‖ ≤ max B A := by
    by_cases hx : 4 ≤ ‖x - z‖
    · rw [Real.norm_eq_abs]
      exact (hfar x hx).trans (le_max_right _ _)
    · have hmem : x ∈ Metric.closedBall z 4 := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact le_of_not_ge hx
      exact (hB x hmem).trans (le_max_left _ _)
  refine (hi.norm.const_mul (max B A)).mono'
    (hc.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_pow, pow_two]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

private lemma uniqueness_secondPartial_continuous
    {N : Plane → ℝ} (hN : ContDiff ℝ ∞ N) (i j : Fin 2) :
    Continuous (secondPartial i j N) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ N) :=
    hN.fderiv_right (by simp)
  have hj : ContDiff ℝ ∞ (fun x => fderiv ℝ N x (basisVec j)) :=
    hD.clm_apply contDiff_const
  have hDj : ContDiff ℝ ∞
      (fderiv ℝ (fun x => fderiv ℝ N x (basisVec j))) :=
    hj.fderiv_right (by simp)
  exact hDj.continuous.clm_apply continuous_const

private lemma uniqueness_pressure_component
    {a b : Plane → Plane} {M : ℝ} (hM : 0 ≤ M)
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (hba : ∀ᵐ x, ‖a x‖ ≤ M) (hbb : ∀ᵐ x, ‖b x‖ ≤ M)
    (i j : Fin 2) {H w : Plane → ℝ} {A B : ℝ}
    (hH : Integrable H volume) (hH2 : Integrable (fun x => H x ^ 2) volume)
    (hB : (∫ x, H x ^ 2) ≤ B)
    (hw : Integrable w volume) (hw0 : ∀ x, 0 ≤ w x)
    (hdom : ∀ x, 1 ≤ w x ∨ |H x| ≤ A * w x) :
    |(∫ x, a x i * a x j * H x) - (∫ x, b x i * b x j * H x)| ≤
      M * ((∫ x, w x * ‖a x - b x‖ ^ 2) + B + A ^ 2 * ∫ x, w x) := by
  have hai := uniqueness_tensor_integrable hM ha hba i j hH
  have hbi := uniqueness_tensor_integrable hM hb hbb i j hH
  have hd := uniqueness_weighted_integrable ha hb hba hbb hw hw0
  have hg := ((hd.add hH2).add (hw.const_mul (A ^ 2))).const_mul M
  rw [← integral_sub hai hbi, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, M * (w x * ‖a x - b x‖ ^ 2 + H x ^ 2 + A ^ 2 * w x) := by
      refine integral_mono_ae (hai.sub hbi).norm hg ?_
      filter_upwards [hba, hbb] with x hax hbx
      change ‖a x i * a x j * H x - b x i * b x j * H x‖ ≤
        M * (w x * ‖a x - b x‖ ^ 2 + H x ^ 2 + A ^ 2 * w x)
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      calc
        _ ≤ 2 * M * ‖a x - b x‖ * |H x| :=
          mul_le_mul_of_nonneg_right (uniqueness_tensor hax hbx i j) (abs_nonneg _)
        _ = M * (2 * ‖a x - b x‖ * |H x|) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hM
          simpa only [sq_abs] using
            (uniqueness_young (norm_nonneg (a x - b x)) (hw0 x) (hdom x))
    _ = M * ((∫ x, w x * ‖a x - b x‖ ^ 2) + (∫ x, H x ^ 2) +
        A ^ 2 * ∫ x, w x) := by
      have hs : Integrable (fun x => w x * ‖a x - b x‖ ^ 2 + H x ^ 2) volume := hd.add hH2
      rw [integral_const_mul, integral_add hs (hw.const_mul (A ^ 2)),
        integral_add hd hH2, integral_const_mul]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (add_le_add_right hB _) _) hM

private lemma uniqueness_sum_bound (X Y : Fin 2 → Fin 2 → ℝ) {B : ℝ}
    (h : ∀ i j, |X i j - Y i j| ≤ B) :
    |(-∑ i, ∑ j, X i j) - (-∑ i, ∑ j, Y i j)| ≤ 4 * B := by
  have h00 := abs_le.mp (h 0 0)
  have h01 := abs_le.mp (h 0 1)
  have h10 := abs_le.mp (h 1 0)
  have h11 := abs_le.mp (h 1 1)
  simp only [Fin.sum_univ_two]
  rw [abs_le]
  constructor <;> linarith

/-- The estimate of the difference of the pressures holds for all bounded velocities. -/
lemma uniqueness_pressure :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 0 ≤ M → ∀ a b : Plane → Plane,
      AEStronglyMeasurable a volume → AEStronglyMeasurable b volume →
      (∀ᵐ x, ‖a x‖ ≤ M) → (∀ᵐ x, ‖b x‖ ≤ M) →
      PressureControl C M a b := by
  obtain ⟨C, hC, hpot⟩ := exists_potential
  refine ⟨C, hC, ?_⟩
  intro M hM a b ha hb hba hbb p q hp hq z f w hf hfc hfs hf0 hw hw0 hw1 hwnear hwfar
  obtain ⟨N, hN, hNf, hNi, hN2, hNfar⟩ := hpot z f hf hfs hf0
  have heq : Δ N = f := funext hNf
  have hNc : HasCompactSupport (Δ N) := by rwa [heq]
  have hN0 : (∫ x, Δ N x) = 0 := by rwa [heq]
  have haeq := hp.2 N hN hNc hN0 hNi
  have hbeq := hq.2 N hN hNc hN0 hNi
  rw [heq] at haeq hbeq
  rw [haeq, hbeq]
  refine uniqueness_sum_bound
    (fun i j => ∫ x, a x i * a x j * secondPartial i j N x)
    (fun i j => ∫ x, b x i * b x j * secondPartial i j N x) ?_
  intro i j
  let A := C * ∫ x, |f x|
  have hA : 0 ≤ A := by
    exact mul_nonneg hC.le (integral_nonneg fun x => abs_nonneg _)
  have hfar (x : Plane) (hx : 4 ≤ ‖x - z‖) :
      |secondPartial i j N x| ≤ A * w x := by
    calc
      _ ≤ C * ‖x - z‖⁻¹ ^ 3 * ∫ y, |f y| := hNfar i j x hx
      _ = A * ‖x - z‖⁻¹ ^ 3 := by
        dsimp [A]
        ring
      _ ≤ A * w x := mul_le_mul_of_nonneg_left (hwfar x hx) hA
  have hsq : Integrable (fun x => secondPartial i j N x ^ 2) volume := by
    refine uniqueness_square_integrable (z := z) (A := A)
      (uniqueness_secondPartial_continuous hN i j) (hNi i j) ?_
    intro x hx
    exact (hfar x hx).trans (mul_le_of_le_one_right hA (hw1 x))
  refine uniqueness_pressure_component hM ha hb hba hbb i j
    (hNi i j) hsq (hN2 i j) hw hw0 ?_
  intro x
  by_cases hx : 4 ≤ ‖x - z‖
  · exact Or.inr (hfar x hx)
  · exact Or.inl (hwnear x (lt_of_not_ge hx))

end NestedVortices
