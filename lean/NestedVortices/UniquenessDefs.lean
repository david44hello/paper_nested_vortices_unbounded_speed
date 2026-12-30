-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.DiscCutoff
public import NestedVortices.SmoothToWeak

/-!
# Notions for the proof of Lemma 4.1

The difference of two solutions is mollified in space and tested with its own localized
mollification.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- A bump function with support in the disc of radius `1/(4(n+1))`. -/
def molBump (n : ℕ) : ContDiffBump (0 : Plane) where
  rIn := 1 / (8 * ((n : ℝ) + 1))
  rOut := 1 / (4 * ((n : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith

/-- The mollifier with integral one and support in the disc of radius `1/(4(n+1))`. -/
def mol (n : ℕ) : Plane → ℝ := (molBump n).normed volume

/-- The mollification `ρ * f` of a field. -/
def mollify (ρ : Plane → ℝ) (f : Plane → Plane) (x : Plane) : Plane := ∫ y, ρ (x - y) • f y

/-- The cutoff about `z`: it is one on the disc of radius one and vanishes from the radius `3/2`
on. -/
def localCutoff (g : Cutoff) (z x : Plane) : ℝ := discCutoff g (3 / 4) (x - z)

/-- The test field `ρ * (θ (ρ * d))`. -/
def localTest (ρ θ : Plane → ℝ) (d : Plane → Plane) : Plane → Plane :=
  mollify ρ fun y => θ y • mollify ρ d y

/-- The right side of the momentum equation for the difference of two solutions `a` and `b` with the
pressures `p` and `q`, tested with the field `φ`. -/
def momentumPairing (a b : Plane → Plane) (p q : Plane → ℝ) (φ : Plane → Plane) : ℝ :=
  (∫ x, (⟪a x, fderiv ℝ φ x (a x)⟫_ℝ - ⟪b x, fderiv ℝ φ x (b x)⟫_ℝ))
    + ((∫ x, p x * divergence φ x) - ∫ x, q x * divergence φ x)

/-- The estimate of the difference of two canonical pressures, tested with a function `f` that is
supported in a disc of radius two and has mean zero. The weight `w` is at least one near the disc
and decays like the third power of the distance. -/
def PressureControl (C M : ℝ) (a b : Plane → Plane) : Prop :=
  ∀ p q : Plane → ℝ, IsCanonicalPressure a p → IsCanonicalPressure b q →
    ∀ (z : Plane) (f w : Plane → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ x, 2 < ‖x - z‖ → f x = 0) →
      (∫ x, f x) = 0 →
      Integrable w volume → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
      (∀ x, ‖x - z‖ < 4 → 1 ≤ w x) →
      (∀ x, 4 ≤ ‖x - z‖ → ‖x - z‖⁻¹ ^ 3 ≤ w x) →
      |(∫ x, p x * f x) - (∫ x, q x * f x)| ≤
        4 * (M * ((∫ x, w x * ‖a x - b x‖ ^ 2) +
          C * (∫ x, f x ^ 2) + (C * ∫ x, |f x|) ^ 2 * ∫ x, w x))

end NestedVortices
