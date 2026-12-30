-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Oseen

/-!
# Examples for the definitions

A constant field belongs to the data space, and it is a mild solution of the Navier--Stokes
equations for every positive viscosity. So the definitions of Section 1.1 have solutions that are
not zero. The nonlinear term vanishes because the Oseen kernel is odd.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

lemma heatKernel_neg (t : ℝ) (x : Plane) : heatKernel t (-x) = heatKernel t x := by
  unfold heatKernel
  rw [norm_neg]

lemma heatKernel_contDiff (n : ℕ) (s : ℝ) : ContDiff ℝ n (heatKernel s) :=
  (oseen_contDiff s).of_le (by exact_mod_cast le_top)

/-- The Oseen kernel is an odd function of the space variable. -/
theorem oseenKernel_neg (j k l : Fin 2) (t : ℝ) (x : Plane) :
    oseenKernel j k l t (-x) = -oseenKernel j k l t x := by
  have he : ∀ s : ℝ, (fun y : Plane => heatKernel s ((-1 : ℝ) • y)) = heatKernel s := fun s =>
    funext fun y => by rw [neg_one_smul, heatKernel_neg]
  have h1 : ∀ s : ℝ, oseenThird j k l s (-x) = -oseenThird j k l s x := by
    intro s
    have h2 := congrFun (iteratedFDeriv_comp_const_smul (-1 : ℝ) (heatKernel_contDiff 3 s)) x
    rw [he s, neg_one_smul] at h2
    have h3 : iteratedFDeriv ℝ 3 (heatKernel s) x
        = (-1 : ℝ) • iteratedFDeriv ℝ 3 (heatKernel s) (-x) := by
      rw [h2]
      norm_num
    unfold oseenThird
    rw [h3]
    change _ = -((-1 : ℝ) * iteratedFDeriv ℝ 3 (heatKernel s) (-x)
      ![basisVec l, basisVec j, basisVec k])
    ring
  have h2 : fderiv ℝ (heatKernel t) (-x) (basisVec l)
      = -fderiv ℝ (heatKernel t) x (basisVec l) := by
    have h3 : fderiv ℝ (heatKernel t) x = (-1 : ℝ) • fderiv ℝ (heatKernel t) (-x) := by
      have h4 := fderiv_comp_smul (f := heatKernel t) (x := x) (-1 : ℝ)
      rwa [he t, neg_one_smul ℝ x] at h4
    rw [h3]
    change _ = -((-1 : ℝ) * fderiv ℝ (heatKernel t) (-x) (basisVec l))
    ring
  rw [oseenKernel_eq, oseenKernel_eq, h2, neg_add, ← integral_neg]
  simp only [h1]
  congr 1
  split_ifs
  · rfl
  · exact neg_zero.symm

/-- A constant field belongs to the data space of Section 1.1. -/
theorem isBUCDivergenceFree_const (c : Plane) : IsBUCDivergenceFree fun _ => c where
  uniformContinuous := uniformContinuous_const
  bounded := ⟨‖c‖, fun _ => le_rfl⟩
  divergence_free := fun φ hφ hc =>
    integral_fderiv_apply_eq_zero (hφ.of_le (by simp)) hc c

/-- A constant field is a mild solution of the Navier--Stokes equations. -/
theorem isMildSolution_const {ν : ℝ} (hν : 0 < ν) (c : Plane) :
    IsMildSolution ν (fun _ => c) fun _ _ => c where
  initial := rfl
  mem_space := fun _ _ => isBUCDivergenceFree_const c
  continuous := fun t _ => by
    rw [Metric.tendstoUniformly_iff]
    exact fun ε hε => Eventually.of_forall fun _ _ => by rwa [dist_self]
  integral_equation := fun t ht x j => by
    have h1 : ∫ y, heatKernel (ν * t) (x - y) * c j = c j := by
      rw [integral_mul_const, integral_sub_left_eq_self (heatKernel (ν * t)) volume x,
        integral_heatKernel (mul_pos hν ht), one_mul]
    have h2 : ∀ s, ∫ y, ∑ k, ∑ l, oseenKernel j k l (ν * (t - s)) (x - y) * (c k * c l) = 0 := by
      intro s
      let F : Plane → ℝ := fun z => ∑ k, ∑ l, oseenKernel j k l (ν * (t - s)) z * (c k * c l)
      have hF : ∀ z, F (-z) = -F z := fun z => by
        simp only [F, oseenKernel_neg, neg_mul, Finset.sum_neg_distrib]
      have h3 : ∫ z, F z = -∫ z, F z := by
        rw [← integral_neg, ← integral_neg_eq_self F volume]
        exact integral_congr_ae (ae_of_all _ hF)
      change ∫ y, F (x - y) = 0
      rw [integral_sub_left_eq_self F volume x]
      linarith only [h3]
    rw [h1]
    simp only [h2, integral_zero, sub_zero]

end NestedVortices
