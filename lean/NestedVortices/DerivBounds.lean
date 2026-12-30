-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Calculus

/-!
# Proposition 4.2, part (1): bounds of the derivatives, uniform in the number of levels
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- `∑_{k < j ≤ J} 9^{-j} ≤ 9^{-k}/8`. -/
lemma sum_Ioc_inv_pow_le (k J : ℕ) :
    ∑ j ∈ Finset.Ioc k J, ((9 : ℝ) ^ j)⁻¹ ≤ 1 / 8 * ((9 : ℝ) ^ k)⁻¹ := by
  rcases le_total J k with h | h
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have : ∑ j ∈ Finset.Ioc k J, ((9 : ℝ) ^ j)⁻¹
        = 1 / 8 * ((9 : ℝ) ^ k)⁻¹ - 1 / 8 * ((9 : ℝ) ^ J)⁻¹ := by
      induction J, h using Nat.le_induction with
      | base => simp
      | succ n hn ih => rw [Finset.sum_Ioc_succ_top (by omega), ih, pow_succ, mul_inv]; ring
    rw [this]
    have : (0 : ℝ) ≤ 1 / 8 * ((9 : ℝ) ^ J)⁻¹ := by positivity
    linarith

theorem contDiff_vortex (g : Cutoff) (j : ℕ) : ContDiff ℝ ∞ (vortex g j) :=
  contDiff_scaledVortex g _ (by positivity)

theorem contDiff_nestedFlow (g : Cutoff) (J : ℕ) (t : ℝ) : ContDiff ℝ ∞ (nestedFlow g J t) := by
  unfold nestedFlow
  exact ContDiff.sum fun j _ => (contDiff_vortex g j).comp (contDiff_id.sub contDiff_const)

/-- For `m ≥ 1` the derivatives of order `m` of `u^J(t)` are bounded independently of `J` and `t`.
The proof uses `|∇^m V_j| ≤ C_m ℓ_j^{-m}` and a geometric series. -/
theorem exists_iteratedFDeriv_nestedFlow_le (g : Cutoff) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ) (t : ℝ) (x : Plane),
      ‖iteratedFDeriv ℝ m (nestedFlow g J t) x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_iteratedFDeriv_unit_le g m
  refine ⟨C, hC0, fun J t x => ?_⟩
  have hs : ∀ j ∈ Finset.Icc 1 J, ContDiff ℝ m fun y => vortex g j (y - centre J j t) :=
    fun j _ => ((contDiff_vortex g j).comp (contDiff_id.sub contDiff_const)).of_le
      (by exact_mod_cast le_top)
  have h1 : iteratedFDeriv ℝ m (nestedFlow g J t) x
      = ∑ j ∈ Finset.Icc 1 J, iteratedFDeriv ℝ m (fun y => vortex g j (y - centre J j t)) x := by
    rw [show nestedFlow g J t = ∑ j ∈ Finset.Icc 1 J, fun y => vortex g j (y - centre J j t) by
      funext y; simp [nestedFlow, Finset.sum_apply]]
    exact iteratedFDeriv_sum_apply fun j hj => (hs j hj).contDiffAt
  rw [h1]
  calc ‖∑ j ∈ Finset.Icc 1 J, iteratedFDeriv ℝ m (fun y => vortex g j (y - centre J j t)) x‖
      ≤ ∑ j ∈ Finset.Icc 1 J, ((9 : ℝ) ^ j)⁻¹ * C := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [iteratedFDeriv_comp_sub]
        refine (norm_iteratedFDeriv_scaledVortex_le hC (by positivity) (by positivity) _).trans ?_
        rw [inv_mul_cancel₀ (by positivity), one_mul]
        refine mul_le_mul_of_nonneg_right ?_ hC0
        exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
          (by omega)
    _ = (∑ j ∈ Finset.Ioc 0 J, ((9 : ℝ) ^ j)⁻¹) * C := by rw [Finset.sum_mul]; rfl
    _ ≤ 1 * C := by
        refine mul_le_mul_of_nonneg_right ((sum_Ioc_inv_pow_le 0 J).trans ?_) hC0
        norm_num
    _ = C := one_mul C

end NestedVortices
