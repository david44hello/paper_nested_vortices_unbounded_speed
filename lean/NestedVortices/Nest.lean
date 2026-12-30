-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Calculus

/-!
# Lemma 3.1: a compactly supported flow in the rigid core of a vortex, and its iteration
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Radial swirls -/

lemma contDiff_primitive {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (b : ℝ) :
    ContDiff ℝ ∞ fun σ => ∫ τ in b..σ, h τ := by
  have hd : ∀ σ, HasDerivAt (fun σ => ∫ τ in b..σ, h τ) (h σ) σ := fun σ =>
    intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable _ _)
      (hh.continuous.stronglyMeasurableAtFilter _ _) hh.continuous.continuousAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun σ => (hd σ).differentiableAt, ?_⟩
  rw [show deriv (fun σ => ∫ τ in b..σ, h τ) = h from funext fun σ => (hd σ).deriv]
  exact hh

lemma hasFDerivAt_comp_norm_sq {h : ℝ → ℝ} {h' : ℝ} {y : Plane} (hh : HasDerivAt h h' (‖y‖ ^ 2)) :
    HasFDerivAt (fun x : Plane => h (‖x‖ ^ 2)) (h' • ((2 : ℝ) • innerSL ℝ y)) y := by
  have h2 : HasFDerivAt (fun x : Plane => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
    have := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    convert this using 1
    ext v; simp [two_smul, two_mul]
  exact hh.comp_hasFDerivAt y h2

lemma gradient_radial {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (b : ℝ) (y : Plane) :
    gradient (fun x : Plane => 1 / 2 * ∫ τ in b..‖x‖ ^ 2, h τ) y = h (‖y‖ ^ 2) • y := by
  have hd : HasDerivAt (fun σ => ∫ τ in b..σ, h τ) (h (‖y‖ ^ 2)) (‖y‖ ^ 2) :=
    intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable _ _)
      (hh.continuous.stronglyMeasurableAtFilter _ _) hh.continuous.continuousAt
  refine gradient_eq_of_hasFDerivAt ((hasFDerivAt_comp_norm_sq hd).const_mul (1 / 2)) fun v => ?_
  rw [real_inner_smul_left]
  change (1 / 2 : ℝ) * (h (‖y‖ ^ 2) * (2 * ⟪y, v⟫_ℝ)) = _
  ring

lemma fderiv_swirl {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (y v : Plane) :
    fderiv ℝ (fun x : Plane => h (‖x‖ ^ 2) • perp x) y v =
      (2 * deriv h (‖y‖ ^ 2) * ⟪y, v⟫_ℝ) • perp y + h (‖y‖ ^ 2) • perp v := by
  have hd := ((hh.differentiable (by simp)) (‖y‖ ^ 2)).hasDerivAt
  have hs : HasFDerivAt (fun x : Plane => h (‖x‖ ^ 2) • perp x) _ y :=
    (hasFDerivAt_comp_norm_sq hd).smul perpL.hasFDerivAt
  rw [hs.fderiv]
  change h (‖y‖ ^ 2) • perp v + (deriv h (‖y‖ ^ 2) * (2 * ⟪y, v⟫_ℝ)) • perp y = _
  rw [add_comm]; congr 2; ring

/-- The self-interaction of a swirl is a gradient. -/
lemma fderiv_swirl_self {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (b : ℝ) (y : Plane) :
    fderiv ℝ (fun x : Plane => h (‖x‖ ^ 2) • perp x) y (h (‖y‖ ^ 2) • perp y) =
      -gradient (fun x : Plane => 1 / 2 * ∫ τ in b..‖x‖ ^ 2, h τ ^ 2) y := by
  rw [fderiv_swirl hh, gradient_radial (hh.pow 2) b y, inner_smul_right, inner_self_perp,
    perp_smul, perp_perp]
  simp only [mul_zero, zero_smul, zero_add, smul_neg, smul_smul, pow_two]

/-- A single vortex is a steady solution. -/
theorem scaledVortex_compactEuler (g : Cutoff) (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ P F : Plane → ℝ,
      CompactEuler (2 * ℓ) (fun _ => scaledVortex g A ℓ) (fun _ => P) (fun _ => F) := by
  set h : ℝ → ℝ := fun σ => A * sqProfile g (σ / ℓ ^ 2) with hdef
  have hh : ContDiff ℝ ∞ h :=
    contDiff_const.mul ((contDiff_sqProfile g).comp (contDiff_id.div_const _))
  have h0 : ∀ σ, (2 * ℓ) ^ 2 ≤ σ → h σ = 0 := fun σ hσ => by
    rw [hdef]; simp only
    rw [sqProfile_eq_zero g ((le_div_iff₀ (by positivity)).2 (by linarith)), mul_zero]
  have hV : scaledVortex g A ℓ = fun x => h (‖x‖ ^ 2) • perp x :=
    funext fun x => scaledVortex_eq_sqProfile g A hℓ x
  have hprim : ∀ k : ℝ → ℝ, ContDiff ℝ ∞ k →
      ContDiff ℝ ∞ fun x : Plane => 1 / 2 * ∫ τ in (2 * ℓ) ^ 2..‖x‖ ^ 2, k τ := fun k hk =>
    contDiff_const.mul ((contDiff_primitive hk _).comp (contDiff_norm_sq ℝ))
  have hzero : ∀ k : ℝ → ℝ, (∀ σ, (2 * ℓ) ^ 2 ≤ σ → k σ = 0) → ∀ x : Plane, 2 * ℓ < ‖x‖ →
      1 / 2 * ∫ τ in (2 * ℓ) ^ 2..‖x‖ ^ 2, k τ = 0 := by
    intro k hk x hx
    have hle : (2 * ℓ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx.le 2
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero,
      mul_zero]
    intro τ hτ
    rw [uIcc_of_le hle] at hτ
    exact hk τ hτ.1
  refine ⟨fun x => 1 / 2 * ∫ τ in (2 * ℓ) ^ 2..‖x‖ ^ 2, h τ ^ 2,
    fun x => 1 / 2 * ∫ τ in (2 * ℓ) ^ 2..‖x‖ ^ 2, h τ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (contDiff_scaledVortex g A hℓ).comp contDiff_snd
  · exact (hprim _ (hh.pow 2)).comp contDiff_snd
  · intro t x
    rw [deriv_const, zero_add, hV]
    exact fderiv_swirl_self hh _ x
  · intro t x
    have : scaledVortex g A ℓ =
        fun y => perp (gradient (fun x => 1 / 2 * ∫ τ in (2 * ℓ) ^ 2..‖x‖ ^ 2, h τ) y) := by
      rw [hV]; funext y; rw [gradient_radial hh, perp_smul]
    rw [this]; exact divergence_perp_gradient (hprim h hh) x
  · exact (hprim h hh).comp contDiff_snd
  · intro t x; rw [hV, gradient_radial hh, perp_smul]
  · intro t x hx
    exact ⟨scaledVortex_of_ge g A hℓ hx.le,
      hzero _ (fun σ hσ => by simp only [h0 σ hσ]; norm_num) x hx, hzero h h0 x hx⟩

/-! ### Rotations -/

/-- The rotation as a continuous linear map. -/
def rotL (θ : ℝ) : Plane →L[ℝ] Plane :=
  Real.cos θ • ContinuousLinearMap.id ℝ Plane + Real.sin θ • perpL

@[simp] lemma rotL_apply (θ : ℝ) (x : Plane) : rotL θ x = rot θ x := by simp [rotL, rot]

lemma rot_add (θ : ℝ) (x y : Plane) : rot θ (x + y) = rot θ x + rot θ y := by
  simpa using (rotL θ).map_add x y

lemma rot_sub (θ : ℝ) (x y : Plane) : rot θ (x - y) = rot θ x - rot θ y := by
  simpa using (rotL θ).map_sub x y

lemma rot_neg (θ : ℝ) (x : Plane) : rot θ (-x) = -rot θ x := by
  simpa using (rotL θ).map_neg x

lemma rot_smul (θ c : ℝ) (x : Plane) : rot θ (c • x) = c • rot θ x := by
  simp only [rot, perp_smul, smul_add, smul_smul, mul_comm c]

@[simp] lemma rot_zero_vec (θ : ℝ) : rot θ 0 = 0 := by simp [rot]

lemma rot_sum {ι : Type*} (θ : ℝ) (s : Finset ι) (f : ι → Plane) :
    rot θ (∑ i ∈ s, f i) = ∑ i ∈ s, rot θ (f i) := by
  simp only [rot, perp_sum, Finset.smul_sum, Finset.sum_add_distrib]

lemma inner_rot (θ : ℝ) (x y : Plane) : ⟪x, rot θ y⟫_ℝ = ⟪rot (-θ) x, y⟫_ℝ := by
  rw [inner_eq, inner_eq]; simp [rot]; ring

lemma rot_scaledVortex (g : Cutoff) (A ℓ θ : ℝ) (y : Plane) :
    rot θ (scaledVortex g A ℓ y) = scaledVortex g A ℓ (rot θ y) := by
  simp only [scaledVortex, rot_smul, norm_rot, rot_perp]

lemma contDiff_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : E → ℝ} {y : E → Plane}
    (hθ : ContDiff ℝ ∞ θ) (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ fun e => rot (θ e) (y e) :=
  ((Real.contDiff_cos.comp hθ).smul hy).add
    ((Real.contDiff_sin.comp hθ).smul (perpL.contDiff.comp hy))

lemma hasDerivAt_rot {θ : ℝ → ℝ} {θ' : ℝ} {y : ℝ → Plane} {y' : Plane} {t : ℝ}
    (hθ : HasDerivAt θ θ' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => rot (θ s) (y s)) (θ' • perp (rot (θ t) (y t)) + rot (θ t) y') t := by
  have h1 : HasDerivAt (fun s => Real.cos (θ s) • y s) _ t := hθ.cos.smul hy
  have h2 : HasDerivAt (fun s => Real.sin (θ s) • perp (y s)) _ t :=
    hθ.sin.smul (perpL.hasFDerivAt.comp_hasDerivAt t hy)
  refine (h1.add h2).congr_deriv ?_
  ext i; fin_cases i <;> simp [rot] <;> ring

lemma gradient_comp_rot {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (θ : ℝ) (a x : Plane) :
    gradient (fun y => f (rot (-θ) y - a)) x = rot θ (gradient f (rot (-θ) x - a)) := by
  have h1 : HasFDerivAt (fun y => rot (-θ) y - a) (rotL (-θ)) x := by
    simpa using (rotL (-θ)).hasFDerivAt.sub_const (x := x) a
  have h2 : HasFDerivAt (fun y => f (rot (-θ) y - a)) _ x :=
    HasFDerivAt.comp x ((hf.differentiable (by simp)) _).hasFDerivAt h1
  refine gradient_eq_of_hasFDerivAt h2 fun v => ?_
  rw [ContinuousLinearMap.comp_apply, rotL_apply, fderiv_eq_inner_gradient, inner_rot, neg_neg]

/-! ### Functions that vanish outside a disc -/

lemma eq_zero_of_le_norm {F : Type*} [NormedAddCommGroup F] {f : Plane → F} (hf : Continuous f)
    {r : ℝ} (h : ∀ y, r < ‖y‖ → f y = 0) {z : Plane} (hz : r ≤ ‖z‖) : f z = 0 := by
  obtain ⟨w, hw⟩ : ∃ w : Plane, ∀ ε : ℝ, 0 < ε → r < ‖z + ε • w‖ := by
    rcases eq_or_ne z 0 with rfl | hne
    · refine ⟨basisVec 0, fun ε hε => ?_⟩
      rw [zero_add, norm_smul, norm_basisVec, mul_one, Real.norm_of_nonneg hε.le]
      rw [norm_zero] at hz; linarith
    · refine ⟨z, fun ε hε => ?_⟩
      rw [show z + ε • z = (1 + ε) • z by rw [add_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_pos_iff.2 hne]
  have hc : Tendsto (fun ε : ℝ => f (z + ε • w)) (𝓝[>] 0) (𝓝 (f z)) := by
    have : Continuous fun ε : ℝ => f (z + ε • w) := by fun_prop
    have h0 := this.tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have he : (fun ε : ℝ => f (z + ε • w)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using h _ (hw ε hε)
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' he.symm)

lemma fderiv_eq_zero_of_le_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} (hf : ContDiff ℝ ∞ f) {r : ℝ} (h : ∀ y, r < ‖y‖ → f y = 0) {z : Plane}
    (hz : r ≤ ‖z‖) : fderiv ℝ f z = 0 := by
  refine eq_zero_of_le_norm (hf.continuous_fderiv (by simp)) (fun y hy => ?_) hz
  have : f =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with x hx using h x hx
  rw [this.fderiv_eq]; simp

lemma gradient_eq_zero_of_le_norm {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℝ}
    (h : ∀ y, r < ‖y‖ → f y = 0) {z : Plane} (hz : r ≤ ‖z‖) : gradient f z = 0 := by
  rw [gradient, fderiv_eq_zero_of_le_norm hf h hz, map_zero]

/-- **Lemma 3.1.** A flow with support in the disc of radius `r` is placed in the rigid core of a
larger vortex, at distance `|a|` from its centre. The sum of the vortex and the rotated flow is
again a solution. -/
theorem nest (g : Cutoff) (A : ℝ) {ℓ r : ℝ} (hℓ : 0 < ℓ) {W : ℝ → Plane → Plane}
    {q φ : ℝ → Plane → ℝ} (hW : CompactEuler r W q φ) {a : Plane} (ha : ‖a‖ + r ≤ 3 / 2 * ℓ) :
    ∃ p χ : ℝ → Plane → ℝ,
      CompactEuler (2 * ℓ)
        (fun t x => scaledVortex g A ℓ x + rot (A * t) (W t (rot (-(A * t)) x - a))) p χ := by
  obtain ⟨P, F, hV⟩ := scaledVortex_compactEuler g A hℓ
  have hP : ContDiff ℝ ∞ P := contDiff_slice hV.solution.smooth_pressure 0
  have hF : ContDiff ℝ ∞ F := contDiff_slice hV.smooth_stream 0
  have hz : ContDiff ℝ ∞ fun z : ℝ × Plane => (z.1, rot (-(A * z.1)) z.2 - a) :=
    contDiff_fst.prodMk
      ((contDiff_rot (contDiff_const.mul contDiff_fst).neg contDiff_snd).sub contDiff_const)
  have hWs : ∀ t, ContDiff ℝ ∞ (W t) := fun t => contDiff_slice hW.solution.smooth_velocity t
  have hqs : ∀ t, ContDiff ℝ ∞ (q t) := fun t => contDiff_slice hW.solution.smooth_pressure t
  have hφs : ∀ t, ContDiff ℝ ∞ (φ t) := fun t => contDiff_slice hW.smooth_stream t
  have hout : ∀ t x, 3 / 2 * ℓ ≤ ‖x‖ → r ≤ ‖rot (-(A * t)) x - a‖ := fun t x hx => by
    have := norm_sub_norm_le (rot (-(A * t)) x) a
    rw [norm_rot] at this; linarith
  have hstream : ∀ t x, gradient (fun y => F y + φ t (rot (-(A * t)) y - a)) x
      = gradient F x + rot (A * t) (gradient (φ t) (rot (-(A * t)) x - a)) := by
    intro t x
    rw [← gradient_comp_rot (hφs t)]
    unfold gradient
    rw [← map_add]
    congr 1
    refine fderiv_add ((hF.differentiable (by simp)) x) (((hφs t).comp
      ((contDiff_rot contDiff_const contDiff_id).sub contDiff_const)).differentiable (by simp) x)
  have hSmooth : ContDiff ℝ ∞ fun z : ℝ × Plane => F z.2 + φ z.1 (rot (-(A * z.1)) z.2 - a) :=
    (hF.comp contDiff_snd).add (hW.smooth_stream.comp hz)
  have hstream' : ∀ t x, scaledVortex g A ℓ x + rot (A * t) (W t (rot (-(A * t)) x - a))
      = perp (gradient (fun y => F y + φ t (rot (-(A * t)) y - a)) x) := by
    intro t x
    rw [hstream, perp_add, ← hV.stream 0 x, hW.stream, rot_perp]
  refine ⟨fun t x => P x + (q t (rot (-(A * t)) x - a) + 2 * A * φ t (rot (-(A * t)) x - a)),
    fun t x => F x + φ t (rot (-(A * t)) x - a), ⟨?_, ?_, ?_, ?_⟩, hSmooth, hstream', ?_⟩
  · exact ((contDiff_scaledVortex g A hℓ).comp contDiff_snd).add
      (contDiff_rot (contDiff_const.mul contDiff_fst) (hW.solution.smooth_velocity.comp hz))
  · exact (hP.comp contDiff_snd).add ((hW.solution.smooth_pressure.comp hz).add
      (contDiff_const.mul (hW.smooth_stream.comp hz)))
  · intro t x
    set y : Plane := rot (-(A * t)) x - a with hy
    -- the time derivative
    have hdW : DifferentiableAt ℝ (fun z : ℝ × Plane => W z.1 z.2) (t, y) :=
      hW.solution.smooth_velocity.differentiable (by simp) _
    have hzt : HasDerivAt (fun s => rot (-(A * s)) x - a) (-(A • perp (rot (-(A * t)) x))) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(A * s)) (-A) t := by
        simpa using ((hasDerivAt_id' t).const_mul A).fun_neg
      have h2 := (hasDerivAt_rot h1 (hasDerivAt_const t x)).sub_const a
      simpa using h2
    have hWt : HasDerivAt (fun s => W s (rot (-(A * s)) x - a))
        (deriv (fun s => W s y) t + fderiv ℝ (W t) y (-(A • perp (rot (-(A * t)) x)))) t := by
      have h1 : HasDerivAt (fun s => (s, rot (-(A * s)) x - a))
          ((1 : ℝ), -(A • perp (rot (-(A * t)) x))) t := (hasDerivAt_id t).prodMk hzt
      have h2 := HasFDerivAt.comp_hasDerivAt t (f := fun s => (s, rot (-(A * s)) x - a))
        (l := fun z : ℝ × Plane => W z.1 z.2) hdW.hasFDerivAt h1
      have e1 : deriv (fun s => W s y) t
          = fderiv ℝ (fun z : ℝ × Plane => W z.1 z.2) (t, y) (1, 0) :=
        (hasDerivAt_slice hdW).deriv
      have e2 := fderiv_slice hdW (-(A • perp (rot (-(A * t)) x)))
      rw [e1, show fderiv ℝ (W t) y = fderiv ℝ (fun w => W t w) y from rfl, e2, ← map_add]
      exact h2.congr_deriv (by simp)
    have hut : deriv (fun s => scaledVortex g A ℓ x + rot (A * s) (W s (rot (-(A * s)) x - a))) t
        = A • perp (rot (A * t) (W t y)) + rot (A * t) (deriv (fun s => W s y) t
          - A • fderiv ℝ (W t) y (perp (rot (-(A * t)) x))) := by
      have h1 : HasDerivAt (fun s : ℝ => A * s) A t := by
        simpa using (hasDerivAt_id' t).const_mul A
      have h2 := (hasDerivAt_rot h1 hWt).const_add (scaledVortex g A ℓ x)
      rw [h2.deriv, map_neg, map_smul, ← hy]
      rw [← sub_eq_add_neg (deriv (fun s => W s y) t)]
    -- the space derivative
    have hux : ∀ v, fderiv ℝ
        (fun x => scaledVortex g A ℓ x + rot (A * t) (W t (rot (-(A * t)) x - a))) x v
        = fderiv ℝ (scaledVortex g A ℓ) x v
          + rot (A * t) (fderiv ℝ (W t) y (rot (-(A * t)) v)) := by
      intro v
      have h1 : HasFDerivAt (fun x => rot (-(A * t)) x - a) (rotL (-(A * t))) x := by
        simpa using (rotL (-(A * t))).hasFDerivAt.sub_const (x := x) a
      have h2 : HasFDerivAt (fun x => W t (rot (-(A * t)) x - a))
          ((fderiv ℝ (W t) (rot (-(A * t)) x - a)).comp (rotL (-(A * t)))) x :=
        HasFDerivAt.comp x (((hWs t).differentiable (by simp)) _).hasFDerivAt h1
      have h3 : HasFDerivAt (fun x => rot (A * t) (W t (rot (-(A * t)) x - a)))
          ((rotL (A * t)).comp
            ((fderiv ℝ (W t) (rot (-(A * t)) x - a)).comp (rotL (-(A * t))))) x := by
        have h := (rotL (A * t)).hasFDerivAt.comp x h2
        simpa only [Function.comp_def, rotL_apply] using h
      have h4 : HasFDerivAt
          (fun x => scaledVortex g A ℓ x + rot (A * t) (W t (rot (-(A * t)) x - a))) _ x :=
        (((contDiff_scaledVortex g A hℓ).differentiable (by simp)) x).hasFDerivAt.add h3
      rw [h4.fderiv]; simp [hy]
    -- the pressure gradient
    have hgrad : gradient
        (fun x => P x + (q t (rot (-(A * t)) x - a) + 2 * A * φ t (rot (-(A * t)) x - a))) x
        = gradient P x + rot (A * t) (gradient (q t) y)
          + (2 * A) • rot (A * t) (gradient (φ t) y) := by
      have hc : ContDiff ℝ ∞ fun x : Plane => rot (-(A * t)) x - a :=
        (contDiff_rot contDiff_const contDiff_id).sub contDiff_const
      have d1 := ((hqs t).comp hc).differentiable (by simp) x
      have d2 := ((hφs t).comp hc).differentiable (by simp) x
      rw [hy, ← gradient_comp_rot (hqs t), ← gradient_comp_rot (hφs t)]
      unfold gradient
      rw [← map_smul, ← map_add, ← map_add]
      congr 1
      have h : HasFDerivAt
          (fun x => P x + (q t (rot (-(A * t)) x - a) + 2 * A * φ t (rot (-(A * t)) x - a))) _ x :=
        ((hP.differentiable (by simp)) x).hasFDerivAt.add
          (d1.hasFDerivAt.add (d2.hasFDerivAt.const_mul (2 * A)))
      rw [h.fderiv, add_assoc]; rfl
    have hWeq := hW.solution.momentum t y
    have hVeq : fderiv ℝ (scaledVortex g A ℓ) x (scaledVortex g A ℓ x) = -gradient P x := by
      have := hV.solution.momentum 0 x
      rwa [deriv_const, zero_add] at this
    rw [hut, hux, hgrad]
    have hrr : rot (-(A * t)) (rot (A * t) (W t y)) = W t y := rot_neg_rot _ _
    rw [rot_add (-(A * t)), hrr]
    rcases lt_or_ge ‖x‖ (3 / 2 * ℓ) with hx | hx
    · have hloc : scaledVortex g A ℓ =ᶠ[𝓝 x] fun w => A • perpL w := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with w hw
        exact scaledVortex_of_le g A hℓ (le_of_lt hw)
      have hVx : scaledVortex g A ℓ x = A • perp x := scaledVortex_of_le g A hℓ hx.le
      have hDV : ∀ v, fderiv ℝ (scaledVortex g A ℓ) x v = A • perp v := fun v => by
        rw [hloc.fderiv_eq]
        have : HasFDerivAt (fun w => A • perpL w) (A • perpL) x := perpL.hasFDerivAt.const_smul A
        rw [this.fderiv]; rfl
      have hWst : W t y = perp (gradient (φ t) y) := hW.stream t y
      have hWt' : deriv (fun s => W s y) t = -gradient (q t) y - fderiv ℝ (W t) y (W t y) := by
        rw [← hWeq]; abel
      rw [map_add (fderiv ℝ (scaledVortex g A ℓ) x), hVeq, hDV (rot (A * t) (W t y)), hWt', hVx,
        rot_smul, rot_perp, map_add (fderiv ℝ (W t) y), map_smul (fderiv ℝ (W t) y)]
      have hperp : perp (rot (A * t) (W t y)) = -rot (A * t) (gradient (φ t) y) := by
        rw [← rot_perp, hWst, perp_perp, rot_neg]
      rw [hperp]
      simp only [rot_add, rot_sub, rot_neg, rot_smul]
      module
    · have hry : r ≤ ‖y‖ := hout t x hx
      have e1 : W t y = 0 := eq_zero_of_le_norm (hWs t).continuous
        (fun w hw => (hW.support t w hw).1) hry
      have e2 : fderiv ℝ (W t) y = 0 := fderiv_eq_zero_of_le_norm (hWs t)
        (fun w hw => (hW.support t w hw).1) hry
      have e3 : gradient (q t) y = 0 := gradient_eq_zero_of_le_norm (hqs t)
        (fun w hw => (hW.support t w hw).2.1) hry
      have e4 : gradient (φ t) y = 0 := gradient_eq_zero_of_le_norm (hφs t)
        (fun w hw => (hW.support t w hw).2.2) hry
      have e5 : deriv (fun s => W s y) t = 0 := by
        rw [e2, e3] at hWeq; simpa using hWeq
      rw [e1, e2, e3, e4, e5]
      simp [hVeq]
  · intro t x
    have : (fun x => scaledVortex g A ℓ x + rot (A * t) (W t (rot (-(A * t)) x - a)))
        = fun y => perp (gradient (fun y => F y + φ t (rot (-(A * t)) y - a)) y) :=
      funext fun y => hstream' t y
    rw [this]
    exact divergence_perp_gradient (contDiff_slice hSmooth t) x
  · intro t x hx
    have hry : r ≤ ‖rot (-(A * t)) x - a‖ := hout t x (by linarith)
    have e1 := eq_zero_of_le_norm (hWs t).continuous (fun w hw => (hW.support t w hw).1) hry
    have e2 := eq_zero_of_le_norm (hqs t).continuous (fun w hw => (hW.support t w hw).2.1) hry
    have e3 := eq_zero_of_le_norm (hφs t).continuous (fun w hw => (hW.support t w hw).2.2) hry
    obtain ⟨f1, f2, f3⟩ := hV.support 0 x hx
    simp [e1, e2, e3, f1, f2, f3]

/-- The hierarchy with one more level is the nesting of the old hierarchy in the new vortex. -/
lemma levelField_succ (g : Cutoff) (ℓ A ϑ : ℕ → ℝ) (n : ℕ) (t : ℝ) (x : Plane) :
    levelField g ℓ A ϑ (n + 1) t x = scaledVortex g (A (n + 1)) (ℓ (n + 1)) x
      + rot (A (n + 1) * t) (levelField g ℓ A ϑ n t
        (rot (-(A (n + 1) * t)) x - ℓ (n + 1) • unitVec (ϑ (n + 1)))) := by
  have hang : ∀ i, i ≤ n → levelAngle A ϑ (n + 1) i t = levelAngle A ϑ n i t + A (n + 1) * t := by
    intro i hi
    unfold levelAngle
    rw [Finset.sum_Icc_succ_top (by omega)]; ring
  have htop : levelAngle A ϑ (n + 1) (n + 1) t = ϑ (n + 1) + A (n + 1) * t := by
    simp [levelAngle]
  have hc : ∀ j, j ≤ n → levelCentre ℓ A ϑ (n + 1) j t
      = rot (A (n + 1) * t) (levelCentre ℓ A ϑ n j t + ℓ (n + 1) • unitVec (ϑ (n + 1))) := by
    intro j hj
    unfold levelCentre
    rw [Finset.sum_Ioc_succ_top hj, htop, rot_add, rot_smul, rot_unitVec, rot_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hang i (Finset.mem_Ioc.1 hi).2, rot_smul, rot_unitVec]
  unfold levelField
  rw [Finset.sum_Icc_succ_top (by omega), add_comm]
  congr 1
  · simp [levelCentre]
  · rw [rot_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [rot_scaledVortex, hc j (Finset.mem_Icc.1 hj).2]
    congr 1
    rw [rot_sub, rot_sub, rot_rot_neg, rot_add]
    abel

/-- The general hierarchy of nested vortices whose radii grow by the factor nine is a smooth
solution with compact support. -/
theorem levelField_compactEuler (g : Cutoff) {ℓ : ℕ → ℝ} (A ϑ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    (h9 : ∀ j, ℓ (j + 1) = 9 * ℓ j) {n : ℕ} (hn : 1 ≤ n) :
    ∃ p χ : ℝ → Plane → ℝ, CompactEuler (2 * ℓ n) (levelField g ℓ A ϑ n) p χ := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨P, F, h⟩ := scaledVortex_compactEuler g (A 1) (hℓ 1)
    refine ⟨fun _ => P, fun _ => F, ?_⟩
    have : levelField g ℓ A ϑ 1 = fun _ => scaledVortex g (A 1) (ℓ 1) := by
      funext t x; simp [levelField, levelCentre]
    rwa [this]
  | succ n hn ih =>
    obtain ⟨p, χ, h⟩ := ih
    have ha : ‖ℓ (n + 1) • unitVec (ϑ (n + 1))‖ + 2 * ℓ n ≤ 3 / 2 * ℓ (n + 1) := by
      rw [norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg (hℓ _).le, h9 n]
      linarith [hℓ n]
    obtain ⟨p', χ', h'⟩ := nest g (A (n + 1)) (hℓ (n + 1)) h ha
    refine ⟨p', χ', ?_⟩
    rwa [show levelField g ℓ A ϑ (n + 1) = _ from
      funext fun t => funext fun x => levelField_succ g ℓ A ϑ n t x]

end NestedVortices
