-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.EulerMain
public import NestedVortices.Residual
public import NestedVortices.Energy
public import NestedVortices.VorticitySup
public import NestedVortices.Mild
public import NestedVortices.Series
public import NestedVortices.MildL2
public import NestedVortices.PressureTail

/-!
# Proposition 5.1: the nested flow with a very small viscosity
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Spatial slices and derivatives of differences -/

private lemma viscous_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × Plane → F}
    (hG : ContDiffOn ℝ ∞ G (Ioi (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : Plane) :
    ContDiffAt ℝ ∞ G (t, x) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)) :=
    isOpen_Ioi.prod isOpen_univ
  have hmem : (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Plane) :=
    ⟨ht, mem_univ x⟩
  exact hG.contDiffAt (hopen.mem_nhds hmem)

private lemma viscous_contDiff_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × Plane → F}
    (hG : ContDiffOn ℝ ∞ G (Ioi (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun y => G (t, y)) := by
  have hs : ContDiff ℝ ∞ (fun y : Plane => (t, y)) :=
    contDiff_const.prodMk contDiff_id
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (viscous_contDiffAt hG ht x).comp x hs.contDiffAt

private lemma viscous_differentiable_time {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : ℝ × Plane → F}
    (hG : ContDiffOn ℝ ∞ G (Ioi (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : Plane) :
    DifferentiableAt ℝ (fun s => G (s, x)) t := by
  have hd : DifferentiableAt ℝ G (t, x) :=
    (viscous_contDiffAt hG ht x).differentiableAt (by simp)
  exact (hasDerivAt_slice hd).differentiableAt

private lemma viscous_fderiv_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Plane → F} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x := by
  have h : HasFDerivAt (fun y => f y - g y)
      (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  exact h.fderiv

private lemma viscous_fderiv_sub_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Plane → F} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : Plane) :
    fderiv ℝ (fun y => f y - g y) x v = fderiv ℝ f x v - fderiv ℝ g x v := by
  exact congrArg (fun L : Plane →L[ℝ] F => L v) (viscous_fderiv_sub hf hg)

private lemma viscous_gradient_sub {f g : Plane → ℝ} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y - g y) x = gradient f x - gradient g x := by
  unfold gradient
  rw [viscous_fderiv_sub hf hg, map_sub]

private lemma viscous_divergence_sub {f g : Plane → Plane} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    divergence (fun y => f y - g y) x = divergence f x - divergence g x := by
  simp only [divergence, viscous_fderiv_sub_apply hf hg, PiLp.sub_apply]
  ring

private lemma viscous_vorticity_sub {f g : Plane → Plane} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    vorticity (fun y => f y - g y) x = vorticity f x - vorticity g x := by
  simp only [vorticity, viscous_fderiv_sub_apply hf hg, PiLp.sub_apply]
  ring

private lemma viscous_laplacian_sub {f g : Plane → Plane}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    Δ (fun y => f y - g y) x = Δ f x - Δ g x := by
  have hfg : ContDiff ℝ ∞ (fun y => f y - g y) := hf.sub hg
  rw [laplacian_eq_sum (hfg.of_le two_le_infty),
    laplacian_eq_sum (hf.of_le two_le_infty),
    laplacian_eq_sum (hg.of_le two_le_infty),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (fun y => fderiv ℝ (fun z => f z - g z) y (basisVec i)) =
      fun y => fderiv ℝ f y (basisVec i) - fderiv ℝ g y (basisVec i) := by
    funext y
    exact viscous_fderiv_sub_apply (hf.differentiable (by simp) y)
      (hg.differentiable (by simp) y) (basisVec i)
  have hf' : ContDiff ℝ ∞ (fun y => fderiv ℝ f y (basisVec i)) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hg' : ContDiff ℝ ∞ (fun y => fderiv ℝ g y (basisVec i)) :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [heq]
  exact viscous_fderiv_sub_apply (hf'.differentiable (by simp) x)
    (hg'.differentiable (by simp) x) (basisVec i)

/-- Subtraction of the momentum equations, with the transport term written using
the velocity of the exact solution. -/
private lemma viscous_error_equation {ν t : ℝ} {x e : Plane}
    {u A : ℝ → Plane → Plane} {p pa : Plane → ℝ}
    (hut : DifferentiableAt ℝ (fun s => u s x) t)
    (hAt : DifferentiableAt ℝ (fun s => A s x) t)
    (hu : ContDiff ℝ ∞ (u t)) (hA : ContDiff ℝ ∞ (A t))
    (hp : ContDiff ℝ ∞ p) (hpa : ContDiff ℝ ∞ pa)
    (hueq : deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x)
      = ν • Δ (u t) x - gradient p x)
    (hAeq : deriv (fun s => A s x) t + fderiv ℝ (A t) x (A t x)
      = ν • Δ (A t) x - gradient pa x + e) :
    deriv (fun s => u s x - A s x) t
      = ν • Δ (fun y => u t y - A t y) x
        - fderiv ℝ (fun y => u t y - A t y) x (u t x)
        - fderiv ℝ (A t) x (u t x - A t x)
        - gradient (fun y => p y - pa y) x - e := by
  have hd : HasDerivAt (fun s => u s x - A s x)
      (deriv (fun s => u s x) t - deriv (fun s => A s x) t) t :=
    hut.hasDerivAt.sub hAt.hasDerivAt
  have hdu : deriv (fun s => u s x) t =
      ν • Δ (u t) x - gradient p x - fderiv ℝ (u t) x (u t x) :=
    eq_sub_iff_add_eq.2 hueq
  have hdA : deriv (fun s => A s x) t =
      ν • Δ (A t) x - gradient pa x + e - fderiv ℝ (A t) x (A t x) :=
    eq_sub_iff_add_eq.2 hAeq
  have du := hu.differentiable (by simp) x
  have dA := hA.differentiable (by simp) x
  have dp := hp.differentiable (by simp) x
  have dpa := hpa.differentiable (by simp) x
  rw [hd.deriv, hdu, hdA, viscous_laplacian_sub hu hA x, smul_sub,
    viscous_fderiv_sub_apply du dA, map_sub (fderiv ℝ (A t) x),
    viscous_gradient_sub dp dpa]
  abel

/-! ### Finite energy and the initial condition -/

private lemma viscous_eLpNorm_sub {F : Type*} [NormedAddCommGroup F]
    {f g : Plane → F} {a b : ℝ}
    (hf : eLpNorm f 2 volume ≤ ENNReal.ofReal a)
    (hg : eLpNorm g 2 volume ≤ ENNReal.ofReal b) :
    eLpNorm (fun x => f x - g x) 2 volume ≤ ENNReal.ofReal (|a| + |b|) := by
  let H : Fin 2 → Plane → F := ![f, -g]
  have hsum : eLpNorm (∑ i : Fin 2, H i) 2 volume
      ≤ ∑ i : Fin 2, eLpNorm (H i) 2 volume :=
    eLpNorm_sum_le (by norm_num)
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
  change eLpNorm (f + -g) 2 volume
    ≤ eLpNorm f 2 volume + eLpNorm (-g) 2 volume at hsum
  rw [eLpNorm_neg] at hsum
  change eLpNorm (f - g) 2 volume ≤ ENNReal.ofReal (|a| + |b|)
  rw [sub_eq_add_neg, ENNReal.ofReal_add (abs_nonneg a) (abs_nonneg b)]
  exact hsum.trans (add_le_add
    (hf.trans (ENNReal.ofReal_le_ofReal (le_abs_self a)))
    (hg.trans (ENNReal.ofReal_le_ofReal (le_abs_self b))))

/-- The error tends uniformly to zero at the initial time. -/
private lemma viscous_initial_error {ν R D : ℝ}
    {V u A : ℝ → Plane → Plane} {P χ : ℝ → Plane → ℝ}
    (hV : CompactEuler R V P χ)
    (hu : IsMildSolution ν (V 0) u)
    (hA : ∀ t, 0 < t → ∀ x, ‖A t x - V t x‖ ≤ D * Real.sqrt (ν * t)) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ t ∈ Ioo 0 η, ∀ x, ‖u t x - A t x‖ ≤ ε := by
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  have hinit := hu.continuous 0 le_rfl
  rw [hu.initial] at hinit
  have hm : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ x, dist (V 0 x) (u t x) < ε / 3 :=
    (Metric.tendstoUniformly_iff.1 hinit) (ε / 3) he
  rw [eventually_nhdsWithin_iff] at hm
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, ‖V t x - V 0 x‖ ≤ ε / 3 :=
    eventually_uniform_slice hV.solution.smooth_velocity.continuous (r := R)
      (fun s x hx => (hV.support s x hx).1) 0 he
  have hs : Continuous (fun t : ℝ => D * Real.sqrt (ν * t)) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), D * Real.sqrt (ν * t) < ε / 3 := by
    refine (hs.tendsto 0).eventually_lt_const ?_
    simpa only [mul_zero, Real.sqrt_zero] using he
  have hlim : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → ∀ x, ‖u t x - A t x‖ ≤ ε := by
    filter_upwards [hm, hv, hsmall] with t hmt hvt hst ht x
    have h1 : dist (V 0 x) (u t x) < ε / 3 :=
      hmt (mem_Ici.2 ht.le) x
    rw [dist_comm, dist_eq_norm] at h1
    have h2 := hvt x
    have h3 := hA t ht x
    calc
      ‖u t x - A t x‖ =
          ‖(u t x - V 0 x) - (V t x - V 0 x) - (A t x - V t x)‖ := by
            congr 1
            abel
      _ ≤ ‖u t x - V 0 x‖ + ‖V t x - V 0 x‖ + ‖A t x - V t x‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ε := by linarith only [h1, h2, h3, hst]
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hlim
  refine ⟨η, hη, fun t ht => ?_⟩
  have ht' : t ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  exact (hball ht') ht.1

/-! ### Energy and vorticity of the error -/

/-- The initial vorticities have a bound independent of the number of levels. -/
private lemma viscous_initial_vorticity (g : Cutoff) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (J : ℕ) (x : Plane),
      |vorticity (nestedFlow g J 0) x| ≤ W := by
  obtain ⟨C, hC0, hC⟩ := exists_iteratedFDeriv_nestedFlow_le g (m := 1) le_rfl
  refine ⟨2 * C, by positivity, fun J x => ?_⟩
  have h1 : ‖fderiv ℝ (nestedFlow g J 0) x‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_one] using hC J 0 x
  exact (abs_vorticity_le (nestedFlow g J 0) x).trans
    (mul_le_mul_of_nonneg_left h1 (by norm_num))

/-- The energy and vorticity bounds give a velocity bound on a bounded time interval. -/
private lemma viscous_velocity_bound {u : ℝ → Plane → Plane} {T W L : ℝ}
    (hL : 0 ≤ L)
    (hu : ∀ t, 0 < t → ContDiff ℝ ∞ (u t))
    (hd : ∀ t, 0 < t → ∀ x, divergence (u t) x = 0)
    (hv : ∀ t, 0 < t → ∀ x, |vorticity (u t) x| ≤ W)
    (he : ∀ t ∈ Ioc 0 T, eLpNorm (u t) 2 volume ≤ ENNReal.ofReal L) :
    ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ M := by
  obtain ⟨K, -, hK⟩ := exists_norm_le_of_vorticity
  refine ⟨K * (L / 1 + W * 1), fun t ht => ?_⟩
  exact hK (u t) W L ((hu t ht.1).of_le (by simp)) (hd t ht.1)
    (hv t ht.1) (he t ht) hL 1 one_pos

/-- Apply the energy estimate to the difference between a mild solution and a
smooth approximate solution. -/
private lemma viscous_energy (g : Cutoff) (hS : SmoothMildSolutions)
    (hP : VorticityMaximumPrinciple)
    {ν T R C₀ W ρ B D : ℝ}
    {V u A E : ℝ → Plane → Plane} {P χ pa : ℝ → Plane → ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hC₀ : 0 ≤ C₀) (hρ : 0 ≤ ρ)
    (hV : CompactEuler R V P χ)
    (hW : ∀ x, |vorticity (V 0) x| ≤ W)
    (hu : IsMildSolution ν (V 0) u)
    (hclose : ∀ t, 0 < t → ∀ x, ‖A t x - V t x‖ ≤ D * Real.sqrt (ν * t))
    (hA : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => A z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ))
    (hpa : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => pa z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ))
    (hE : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => E z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ))
    (hR : ∀ t ∈ Ioc 0 T,
      (∀ x, deriv (fun s => A s x) t + fderiv ℝ (A t) x (A t x)
        = ν • Δ (A t) x - gradient (pa t) x + E t x) ∧
      (∀ x, divergence (A t) x = 0) ∧
      (∀ x, ‖fderiv ℝ (A t) x‖ ≤ C₀) ∧
      eLpNorm (A t) 2 volume ≤ ENNReal.ofReal B ∧
      eLpNorm (pa t) 2 volume ≤ ENNReal.ofReal B ∧
      eLpNorm (E t) 2 volume ≤ ENNReal.ofReal ρ) :
    ∀ t ∈ Ioc 0 T,
      ContDiff ℝ 1 (fun x => u t x - A t x) ∧
      (∀ x, divergence (fun y => u t y - A t y) x = 0) ∧
      (∀ x, |vorticity (fun y => u t y - A t y) x| ≤ W + 2 * C₀) ∧
      eLpNorm (fun x => u t x - A t x) 2 volume
        ≤ ENNReal.ofReal (ρ * t * Real.exp (C₀ * t)) := by
  have hV0 : ContDiff ℝ ∞ (V 0) := contDiff_slice hV.solution.smooth_velocity 0
  have hc : HasCompactSupport (V 0) :=
    hasCompactSupport_of_norm (r := R) fun x hx => (hV.support 0 x hx).1
  have hbuc : IsBUCDivergenceFree (V 0) := by
    rw [← hu.initial]
    exact hu.mem_space 0 le_rfl
  obtain ⟨p, hus, hps, hcan, hueq, hud⟩ := hS ν hν (V 0) u hbuc hu
  have hu1 : ∀ t, 0 < t → ContDiff ℝ ∞ (u t) :=
    fun _ ht => viscous_contDiff_slice hus ht
  have hA1 : ∀ t, 0 < t → ContDiff ℝ ∞ (A t) :=
    fun _ ht => viscous_contDiff_slice hA ht
  have hp1 : ∀ t, 0 < t → ContDiff ℝ ∞ (p t) :=
    fun _ ht => viscous_contDiff_slice hps ht
  have hpa1 : ∀ t, 0 < t → ContDiff ℝ ∞ (pa t) :=
    fun _ ht => viscous_contDiff_slice hpa ht
  obtain ⟨L, hL, hu0⟩ := hu.exists_energy_bound hν hc T
  have hu2 : ∀ t ∈ Ioc 0 T, eLpNorm (u t) 2 volume ≤ ENNReal.ofReal L :=
    fun t ht => hu0 t ⟨ht.1.le, ht.2⟩
  have huW : ∀ t, 0 < t → ∀ x, |vorticity (u t) x| ≤ W :=
    hP ν hν (V 0) u ⟨hV0, fun m => (hc.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
      (hV0.continuous_iteratedFDeriv (by exact_mod_cast le_top))⟩ hbuc hu W hW
  obtain ⟨M, hM⟩ := viscous_velocity_bound hL hu1 hud huW hu2
  let w : ℝ → Plane → Plane := fun t x => u t x - A t x
  let q : ℝ → Plane → ℝ := fun t x => p t x - pa t x
  let B₂ : ℝ := |L| + |B|
  have hB₂ : 0 ≤ B₂ := add_nonneg (abs_nonneg L) (abs_nonneg B)
  have hw : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => w z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ univ) := hus.sub hA
  have hq : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => q z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ univ) := hps.sub hpa
  have heq : ∀ t ∈ Ioc 0 T, ∀ x, deriv (fun s => w s x) t
      = ν • Δ (w t) x - fderiv ℝ (w t) x (u t x) - fderiv ℝ (A t) x (w t x)
        - gradient (q t) x - E t x := by
    intro t ht x
    exact viscous_error_equation (u := u) (A := A) (p := p t) (pa := pa t)
      (ν := ν) (t := t) (x := x) (e := E t x)
      (viscous_differentiable_time hus ht.1 x)
      (viscous_differentiable_time hA ht.1 x)
      (hu1 t ht.1) (hA1 t ht.1) (hp1 t ht.1) (hpa1 t ht.1)
      (hueq t ht.1 x) ((hR t ht).1 x)
  have hdw : ∀ t ∈ Ioc 0 T, ∀ x, divergence (w t) x = 0 := by
    intro t ht x
    have du := (hu1 t ht.1).differentiable (by simp) x
    have dA := (hA1 t ht.1).differentiable (by simp) x
    change divergence (fun y => u t y - A t y) x = 0
    rw [viscous_divergence_sub du dA, hud t ht.1 x, (hR t ht).2.1 x, sub_self]
  have hvw : ∀ t ∈ Ioc 0 T, ∀ x, |vorticity (w t) x| ≤ W + 2 * C₀ := by
    intro t ht x
    have du := (hu1 t ht.1).differentiable (by simp) x
    have dA := (hA1 t ht.1).differentiable (by simp) x
    have hvA : |vorticity (A t) x| ≤ 2 * C₀ :=
      (abs_vorticity_le (A t) x).trans
        (mul_le_mul_of_nonneg_left ((hR t ht).2.2.1 x) (by norm_num))
    change |vorticity (fun y => u t y - A t y) x| ≤ W + 2 * C₀
    rw [viscous_vorticity_sub du dA]
    exact (abs_sub _ _).trans (add_le_add (huW t ht.1 x) hvA)
  have hw2 : ∀ t ∈ Ioc 0 T, eLpNorm (w t) 2 volume ≤ ENNReal.ofReal B₂ := by
    intro t ht
    exact viscous_eLpNorm_sub (hu2 t ht) (hR t ht).2.2.2.1
  obtain ⟨Cp, -, hCp⟩ := exists_pressure_tail g
  obtain ⟨Ca, -, hCa⟩ := exists_abs_integral_mul_fderiv_discCutoff_le g
  have hqD : ∀ t ∈ Ioc 0 T, ∀ r : ℝ, 1 ≤ r →
      |∫ x, q t x * fderiv ℝ (discCutoff g r) x (w t x)|
        ≤ (Cp * M * L * B₂ + Ca * |B| * B₂) / r := by
    intro t ht r hr
    have hr0 : 0 < r := one_pos.trans_le hr
    have hwt : ContDiff ℝ ∞ (w t) := (hu1 t ht.1).sub (hA1 t ht.1)
    have h1 := hCp (u t) (w t) (p t) M L B₂ (hu1 t ht.1).continuous (hcan t ht.1) (hM t ht)
      hL hB₂ (hu2 t ht) hwt (hdw t ht) (hw2 t ht) r hr0
    have h2 := hCa (pa t) (w t) |B| B₂ (abs_nonneg _) hB₂ hwt.continuous
      ((hR t ht).2.2.2.2.1.trans (ENNReal.ofReal_le_ofReal (le_abs_self B))) (hw2 t ht) r hr0
    have i1 := integrable_mul_fderiv_discCutoff g hr0 (hp1 t ht.1).continuous hwt.continuous
    have i2 := integrable_mul_fderiv_discCutoff g hr0 (hpa1 t ht.1).continuous hwt.continuous
    have he : ∫ x, q t x * fderiv ℝ (discCutoff g r) x (w t x)
        = (∫ x, p t x * fderiv ℝ (discCutoff g r) x (w t x))
          - ∫ x, pa t x * fderiv ℝ (discCutoff g r) x (w t x) := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun x => sub_mul _ _ _)
    rw [he, add_div]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have h0 : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ t ∈ Ioo 0 η, ∀ x, ‖w t x‖ ≤ ε :=
    viscous_initial_error (A := A) (D := D) hV hu hclose
  have hest : ∀ t ∈ Ioc 0 T,
      eLpNorm (w t) 2 volume ≤ ENNReal.ofReal (ρ * t * Real.exp (C₀ * t)) :=
    energy_estimate g (w := w) (b := u) (A := A) (q := q) (E := E)
      (M := M) (B := B₂) hν hT hC₀ hρ hw hus hA hq hE heq hdw
      (fun t ht => hud t ht.1)
      (fun t ht => hM t ht)
      (fun t ht => (hR t ht).2.2.1)
      hw2 hqD (fun t ht => (hR t ht).2.2.2.2.2) h0
  intro t ht
  have hwt : ContDiff ℝ ∞ (fun x => u t x - A t x) :=
    (hu1 t ht.1).sub (hA1 t ht.1)
  exact ⟨hwt.of_le (by simp), hdw t ht, hvw t ht, hest t ht⟩

/-! ### Choice of the viscosity and decay of the error -/

private lemma viscous_tendsto_time :
    Tendsto (fun J : ℕ => alignTime J + 1) atTop atTop := by
  have hp : Tendsto (fun J : ℕ => (9 : ℝ) ^ J) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hp.eventually (eventually_ge_atTop (b / Real.pi))] with J hJ
  have h1 : b ≤ (9 : ℝ) ^ J * Real.pi :=
    (div_le_iff₀ Real.pi_pos).1 hJ
  rw [mul_comm] at h1
  exact h1.trans (le_add_of_nonneg_right zero_le_one)

private lemma viscous_time_scale {a ν δ : ℝ} (ha : 1 ≤ a)
    (hν : 0 < ν) (hνδ : ν ≤ δ / a ^ 2) :
    ν * (a + 1) * (a + 1) ≤ 4 * δ := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have h1 : ν * a ^ 2 ≤ δ := (le_div_iff₀ (by positivity : 0 < a ^ 2)).1 hνδ
  have h2 : (a + 1) ^ 2 ≤ (2 * a) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 := mul_le_mul_of_nonneg_left h2 hν.le
  linarith only [h1, h3]

/-- Absorb the factor `T^k t` into the exponential by taking the viscosity
constant small enough in terms of `k` as well as `C₀`. -/
private lemma viscous_decay {ν T t c C C₀ δ : ℝ} {k : ℕ}
    (hν : 0 < ν) (hT : 0 < T) (ht : t ∈ Ioc 0 T)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hscale : ν * T * T ≤ 4 * δ)
    (hδ : ((k : ℝ) + C₀ + 3) * (4 * δ) = c) :
    C * T ^ k * Real.exp (-c / (ν * T)) * t * Real.exp (C₀ * t)
      ≤ C * Real.exp (-T) * Real.exp (-T) := by
  have hcost : ((k : ℝ) + C₀ + 3) * T ≤ c / (ν * T) := by
    rw [le_div_iff₀ (mul_pos hν hT)]
    calc
      ((k : ℝ) + C₀ + 3) * T * (ν * T)
          = ((k : ℝ) + C₀ + 3) * (ν * T * T) := by ring
      _ ≤ ((k : ℝ) + C₀ + 3) * (4 * δ) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = c := hδ
  have hexp : (k : ℝ) * T + (-c / (ν * T)) + T + C₀ * t ≤ -T + -T := by
    rw [neg_div]
    linarith only [hcost, mul_le_mul_of_nonneg_left ht.2 hC₀]
  have hdom : T ≤ Real.exp T := by
    linarith only [Real.add_one_le_exp T]
  have hk : T ^ k ≤ Real.exp T ^ k := pow_le_pow_left₀ hT.le hdom k
  have hfirst : C * T ^ k * Real.exp (-c / (ν * T))
      ≤ C * Real.exp T ^ k * Real.exp (-c / (ν * T)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hC)
      (Real.exp_pos _).le
  calc
    C * T ^ k * Real.exp (-c / (ν * T)) * t * Real.exp (C₀ * t)
        ≤ C * Real.exp T ^ k * Real.exp (-c / (ν * T)) *
          Real.exp T * Real.exp (C₀ * t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hfirst (ht.2.trans hdom) ht.1.le (by positivity))
        (Real.exp_pos _).le
    _ = C * Real.exp ((k : ℝ) * T + (-c / (ν * T)) + T + C₀ * t) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      ring
    _ ≤ C * Real.exp (-T + -T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hC
    _ = C * Real.exp (-T) * Real.exp (-T) := by
      rw [Real.exp_add, mul_assoc]

private lemma viscous_error_tendsto (K C W D δ : ℝ) :
    Tendsto (fun J : ℕ =>
      K * (C * Real.exp (-(alignTime J + 1)) + W * Real.exp (-(alignTime J + 1))) +
        D * Real.sqrt (4 * δ / (alignTime J + 1))) atTop (𝓝 0) := by
  have he : Tendsto (fun J : ℕ => Real.exp (-(alignTime J + 1))) atTop (𝓝 0) := by
    simp only [Real.exp_neg]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp viscous_tendsto_time)
  have hi : Tendsto (fun J : ℕ => (alignTime J + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp viscous_tendsto_time
  have hd : Tendsto (fun J : ℕ => 4 * δ / (alignTime J + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul (4 * δ)
  have hs : Tendsto (fun J : ℕ => Real.sqrt (4 * δ / (alignTime J + 1)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hd
  have h1 := ((he.const_mul C).add (he.const_mul W)).const_mul K
  have h2 := hs.const_mul D
  simpa only [mul_zero, add_zero] using h1.add h2

/-- For viscosities up to `δ T_J^{-2}` the Navier--Stokes solution stays uniformly close to the
Euler solution up to the time `T_J + 1`. -/
theorem viscous_closeness (g : Cutoff) (hG : GlobalMildSolutions)
    (hS : SmoothMildSolutions) (hP : VorticityMaximumPrinciple) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ J : ℕ in atTop,
      ∀ ν : ℝ, 0 < ν → ν ≤ δ / alignTime J ^ 2 →
        ∀ u : ℝ → Plane → Plane, IsMildSolution ν (nestedFlow g J 0) u →
          ∀ t ∈ Icc 0 (alignTime J + 1), ∀ x, ‖u t x - nestedFlow g J t x‖ ≤ ε J := by
  clear hG
  obtain ⟨c, C, C₀, k, hc, hC, hC₀, hres⟩ := exists_residual g
  obtain ⟨D, hD, happrox⟩ := exists_approxFlow_sub_le g
  obtain ⟨W, hW0, hW⟩ := viscous_initial_vorticity g
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_of_vorticity
  let δ : ℝ := c / (4 * ((k : ℝ) + C₀ + 3))
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have hchoice : ((k : ℝ) + C₀ + 3) * (4 * δ) = c := by
    rw [← mul_assoc, mul_comm _ (4 : ℝ)]
    exact mul_div_cancel₀ c (by positivity : 4 * ((k : ℝ) + C₀ + 3) ≠ 0)
  let ε : ℕ → ℝ := fun J =>
    K * (C * Real.exp (-(alignTime J + 1)) +
      (W + 2 * C₀) * Real.exp (-(alignTime J + 1))) +
    D * Real.sqrt (4 * δ / (alignTime J + 1))
  have hε0 : ∀ J, 0 ≤ ε J := by
    intro J
    dsimp only [ε]
    positivity
  refine ⟨δ, hδ, ε, viscous_error_tendsto K C (W + 2 * C₀) D δ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    viscous_tendsto_time.eventually (eventually_ge_atTop 2),
    viscous_tendsto_time.eventually (eventually_ge_atTop (4 * δ))]
      with J hJ hlarge hδT
  intro ν hν hνδ u hu t ht x
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst t
    rw [hu.initial, sub_self, norm_zero]
    exact hε0 J
  let T : ℝ := alignTime J + 1
  change (2 : ℝ) ≤ alignTime J + 1 at hlarge
  change 4 * δ ≤ T at hδT
  have ha : 1 ≤ alignTime J := by linarith only [hlarge]
  have hT : 0 < T := by
    dsimp only [T]
    linarith only [hlarge]
  have htT : t ∈ Ioc 0 T := ⟨ht0, ht.2⟩
  have hscale : ν * T * T ≤ 4 * δ :=
    viscous_time_scale ha hν hνδ
  have hνT : ν * T ≤ 4 * δ / T := (le_div_iff₀ hT).2 hscale
  have hνT1 : ν * T ≤ 1 := hνT.trans ((div_le_one hT).2 hδT)
  obtain ⟨P, χ, hV⟩ := nestedFlow_compactEuler g hJ
  obtain ⟨pa, E, B, hA, hpa, hE, hR⟩ := hres J ν hJ hν hνT1
  have hρ : 0 ≤ C * T ^ k * Real.exp (-c / (ν * T)) := by positivity
  have hclose : ∀ s, 0 < s → ∀ y,
      ‖approxFlow g J ν s y - nestedFlow g J s y‖ ≤ D * Real.sqrt (ν * s) :=
    fun s hs => happrox J ν s hν hs
  obtain ⟨hw, hdw, hvw, hew⟩ :=
    viscous_energy g (V := nestedFlow g J) (u := u) (A := approxFlow g J ν)
      (E := E) (pa := pa) (B := B) (D := D) (T := T)
      hS hP hν hT hC₀.le hρ hV (hW J) hu hclose hA hpa hE hR t htT
  let r : ℝ := Real.exp (-T)
  have hr : 0 < r := Real.exp_pos _
  have hdecay : C * T ^ k * Real.exp (-c / (ν * T)) * t * Real.exp (C₀ * t)
      ≤ C * r * r :=
    viscous_decay hν hT htT hC.le hC₀.le hscale hchoice
  have henergy : eLpNorm (fun y => u t y - approxFlow g J ν t y) 2 volume
      ≤ ENNReal.ofReal (C * r * r) :=
    hew.trans (ENNReal.ofReal_le_ofReal hdecay)
  have hpoint : ‖u t x - approxFlow g J ν t x‖
      ≤ K * (C * r * r / r + (W + 2 * C₀) * r) :=
    hK (fun y => u t y - approxFlow g J ν t y) (W + 2 * C₀) (C * r * r)
      hw hdw hvw henergy (by positivity) r hr x
  rw [mul_div_cancel_right₀ _ hr.ne'] at hpoint
  have hνt : ν * t ≤ 4 * δ / T :=
    (mul_le_mul_of_nonneg_left htT.2 hν.le).trans hνT
  have happ : ‖approxFlow g J ν t x - nestedFlow g J t x‖
      ≤ D * Real.sqrt (4 * δ / T) :=
    (hclose t ht0 x).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hνt) hD.le)
  calc
    ‖u t x - nestedFlow g J t x‖ =
        ‖(u t x - approxFlow g J ν t x) +
          (approxFlow g J ν t x - nestedFlow g J t x)‖ := by
            congr 1
            abel
    _ ≤ K * (C * r + (W + 2 * C₀) * r) + D * Real.sqrt (4 * δ / T) :=
      (norm_add_le _ _).trans (add_le_add hpoint happ)
    _ = ε J := rfl

/-! ### The data space -/

/-- A continuous field vanishing outside a fixed disc is uniformly continuous. -/
private lemma viscous_uniformContinuous {v : Plane → Plane} (hv : Continuous v)
    {R : ℝ} (hs : ∀ x, R < ‖x‖ → v x = 0) :
    UniformContinuous v := by
  have huc : UniformContinuousOn v (Metric.closedBall (0 : Plane) (R + 1)) :=
    (isCompact_closedBall (0 : Plane) (R + 1)).uniformContinuousOn_of_continuous
      hv.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  intro x y hxy
  have hxyδ : dist x y < δ := (lt_min_iff.1 hxy).1
  have hxy1 : dist x y < 1 := (lt_min_iff.1 hxy).2
  rw [dist_eq_norm] at hxy1
  have h1 := norm_sub_norm_le x y
  have h2 := norm_sub_norm_le y x
  rw [norm_sub_rev] at h2
  have hcases : (‖x‖ ≤ R + 1 ∧ ‖y‖ ≤ R + 1) ∨ (R < ‖x‖ ∧ R < ‖y‖) := by
    rcases le_or_gt ‖x‖ R with hx | hx
    · exact Or.inl ⟨by linarith, by linarith⟩
    rcases le_or_gt ‖y‖ R with hy | hy
    · exact Or.inl ⟨by linarith, by linarith⟩
    exact Or.inr ⟨hx, hy⟩
  rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hx' : x ∈ Metric.closedBall (0 : Plane) (R + 1) :=
      mem_closedBall_zero_iff.2 hx
    have hy' : y ∈ Metric.closedBall (0 : Plane) (R + 1) :=
      mem_closedBall_zero_iff.2 hy
    apply hd <;> assumption
  · rw [hs x hx, hs y hy, dist_self]
    exact hε

/-- The data `u^J(0)` belong to the data space. -/
theorem nestedFlow_isBUC (g : Cutoff) (J : ℕ) (t : ℝ) : IsBUCDivergenceFree (nestedFlow g J t) := by
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst J
    have he : Finset.Icc 1 0 = (∅ : Finset ℕ) :=
      Finset.Icc_eq_empty (by omega)
    have hz : nestedFlow g 0 t = fun _ => (0 : Plane) := by
      funext x
      rw [nestedFlow, he, Finset.sum_empty]
    rw [hz]
    refine ⟨uniformContinuous_const, ⟨0, fun x => ?_⟩, ?_⟩
    · exact (norm_zero : ‖(0 : Plane)‖ = 0).le
    · intro φ _ _
      simp only [map_zero, integral_zero]
  · obtain ⟨p, χ, h⟩ := nestedFlow_compactEuler g hJ
    have hv : ContDiff ℝ ∞ (nestedFlow g J t) := contDiff_nestedFlow g J t
    have hs : ∀ x, 2 * (9 : ℝ) ^ J < ‖x‖ → nestedFlow g J t x = 0 :=
      fun x hx => (h.support t x hx).1
    have hc : HasCompactSupport (nestedFlow g J t) := hasCompactSupport_of_norm hs
    exact ⟨viscous_uniformContinuous hv.continuous hs,
      hc.exists_bound_of_continuous hv.continuous,
      weaklyDivergenceFree_of_smooth hv (h.solution.divergence_free t)⟩

end NestedVortices
