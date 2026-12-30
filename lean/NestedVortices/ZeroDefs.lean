-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Basic

/-!
# Scales going to zero: the construction of Section 6
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- `λ_m = 9^{-m}`. -/
def lam (m : ℕ) : ℝ := ((9 : ℝ) ^ m)⁻¹

/-- `a_m = m^{-1/2}`. -/
def amp (m : ℕ) : ℝ := (Real.sqrt m)⁻¹

/-- `A_m = a_m / λ_m`. -/
def speed (m : ℕ) : ℝ := amp m / lam m

/-- `Γ_m = ∑_{k ≤ m} A_k`. -/
def totalSpeed (m : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 m, speed k

/-- `b_m = λ_m Γ_m`. -/
def coeff (m : ℕ) : ℝ := lam m * totalSpeed m

/-- `β_m(t) = mπ + Γ_m t`. -/
def phase (m : ℕ) (t : ℝ) : ℝ := m * Real.pi + totalSpeed m * t

/-- The centres: `Y_1 = 0` and `Y_{m+1} = Y_m + λ_m e(β_m)`. -/
def zeroCentre (m : ℕ) (t : ℝ) : Plane := ∑ i ∈ Finset.Ico 1 m, lam i • unitVec (phase i t)

/-- The limit `Y_∞(t)` of the centres. -/
def limitCentre (t : ℝ) : Plane := ∑' i : ℕ, lam (i + 1) • unitVec (phase (i + 1) t)

/-- The vortex `Z_m(y) = A_m g(|y|/λ_m) y^⊥`. -/
def zeroVortex (g : Cutoff) (m : ℕ) : Plane → Plane := scaledVortex g (speed m) (lam m)

/-- The smooth approximation `v^J`. -/
def approxField (g : Cutoff) (J : ℕ) (t : ℝ) (x : Plane) : Plane :=
  ∑ m ∈ Finset.Icc 1 J, zeroVortex g m (x - zeroCentre m t)

/-- The limit field. Away from `Y_∞(t)` the sum is finite. -/
def limitField (g : Cutoff) (t : ℝ) (x : Plane) : Plane :=
  ∑' m : ℕ, zeroVortex g (m + 1) (x - zeroCentre (m + 1) t)

/-- `S_n(t) = ∑_{k ≤ n} b_k e(β_k(t))^⊥`. -/
def partialVelocity (n : ℕ) (t : ℝ) : Plane :=
  ∑ k ∈ Finset.Icc 1 n, coeff k • perp (unitVec (phase k t))

end NestedVortices
