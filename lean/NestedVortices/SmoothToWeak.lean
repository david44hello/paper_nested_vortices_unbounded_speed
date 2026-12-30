-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Nest

/-!
# Smooth solutions with compact support belong to the solution class of Section 1.1
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Integrals over slices -/

lemma contDiff_fderiv_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × Plane → F}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ fun z : ℝ × Plane => deriv (fun s => G (s, z.2)) z.1 := by
  have h : (fun z : ℝ × Plane => deriv (fun s => G (s, z.2)) z.1)
      = fun z => fderiv ℝ G z (1, 0) := by
    funext z; exact (hasDerivAt_slice (hG.differentiable (by simp) (z.1, z.2))).deriv
  rw [h]; exact (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Differentiation under the integral for functions with support in a fixed disc. -/
lemma hasDerivAt_integral_slice {G : ℝ × Plane → ℝ} (hG : ContDiff ℝ ∞ G) {r : ℝ}
    (hs : ∀ t x, r < ‖x‖ → G (t, x) = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, G (s, x)) (∫ x, deriv (fun s => G (s, x)) t) t := by
  have hG' := contDiff_fderiv_time hG
  have hs' : ∀ t x, r < ‖x‖ → deriv (fun s => G (s, x)) t = 0 := by
    intro t x hx
    rw [show (fun s => G (s, x)) = fun _ => 0 from funext fun s => hs s x hx, deriv_const]
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_closedBall (0 : Plane) r)).exists_bound_of_continuousOn hG'.continuous.continuousOn
  have hcs : ∀ s, HasCompactSupport fun x => G (s, x) := fun s =>
    hasCompactSupport_of_norm (hs s)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Plane))
    (F := fun s x => G (s, x)) (F' := fun s x => deriv (fun s => G (s, x)) s) (x₀ := t)
    (s := Metric.ball t 1) (bound := fun x => (Metric.closedBall (0 : Plane) r).indicator
      (fun _ => C) x) (Metric.ball_mem_nhds t one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s => (contDiff_slice hG s).continuous.aestronglyMeasurable
  · exact (contDiff_slice hG t).continuous.integrable_of_hasCompactSupport (hcs t)
  · exact (contDiff_slice hG' t).continuous.aestronglyMeasurable
  · refine ae_of_all _ fun x s hsb => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Plane) r
    · rw [indicator_of_mem hx]
      rw [Real.ball_eq_Ioo] at hsb
      exact hC (s, x) ⟨⟨hsb.1.le, hsb.2.le⟩, hx⟩
    · rw [indicator_of_notMem hx, hs' s x (by simpa using hx), norm_zero]
  · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  · refine ae_of_all _ fun x s _ => ?_
    exact (hasDerivAt_slice (hG.differentiable (by simp) (s, x))).differentiableAt.hasDerivAt

/-- A function with compact support in space-time vanishes outside a cylinder. -/
lemma exists_cylinder {F : Type*} [Zero F] {G : ℝ × Plane → F} (h : HasCompactSupport G) :
    ∃ R : ℝ, 0 < R ∧ ∀ t x, (R < |t| ∨ R < ‖x‖) → G (t, x) = 0 := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall (0 : ℝ × Plane)
  refine ⟨max R 1, lt_max_of_lt_right one_pos, fun t x hx => ?_⟩
  by_contra hne
  have h1 := hR (subset_tsupport G hne)
  rw [mem_closedBall_zero_iff, Prod.norm_def] at h1
  have h2 := (le_max_left _ _).trans h1
  have h3 := (le_max_right _ _).trans h1
  simp only [Real.norm_eq_abs] at h2
  rcases hx with hx | hx
  · linarith [le_max_left R 1]
  · linarith [le_max_left R 1]

/-! ### Products and their derivatives -/

lemma fderiv_inner_apply' {v w : Plane → Plane} {x : Plane} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) (e : Plane) :
    fderiv ℝ (fun y => ⟪v y, w y⟫_ℝ) x e
      = ⟪fderiv ℝ v x e, w x⟫_ℝ + ⟪v x, fderiv ℝ w x e⟫_ℝ := by
  rw [fderiv_inner_apply ℝ hv hw, add_comm]

lemma divergence_add {v w : Plane → Plane} {x : Plane} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    divergence (fun y => v y + w y) x = divergence v x + divergence w x := by
  have h : HasFDerivAt (fun y => v y + w y) (fderiv ℝ v x + fderiv ℝ w x) x :=
    hv.hasFDerivAt.add hw.hasFDerivAt
  unfold divergence
  rw [h.fderiv]; simp; ring

/-- Integration by parts for the transport term. -/
lemma integral_inner_transport {v w : Plane → Plane} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hdiv : ∀ x, divergence v x = 0) (hc : HasCompactSupport v ∨ HasCompactSupport w) :
    ∫ x, (⟪fderiv ℝ v x (v x), w x⟫_ℝ + ⟪v x, fderiv ℝ w x (v x)⟫_ℝ) = 0 := by
  have hf : ContDiff ℝ ∞ fun x => ⟪v x, w x⟫_ℝ := hv.inner ℝ hw
  have hZ : ContDiff ℝ ∞ fun x => ⟪v x, w x⟫_ℝ • v x := hf.smul hv
  have hsupp : HasCompactSupport fun x => ⟪v x, w x⟫_ℝ • v x := by
    rcases hc with hc | hc
    · exact hc.mono fun x hx => by
        simp only [Function.mem_support] at hx ⊢; intro h; simp [h] at hx
    · exact hc.mono fun x hx => by
        simp only [Function.mem_support] at hx ⊢; intro h; simp [h] at hx
  rw [← integral_divergence_eq_zero (hZ.of_le (by simp)) hsupp]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [divergence_smul (hf.differentiable (by simp) x) (hv.differentiable (by simp) x), hdiv x,
    mul_zero, add_zero, fderiv_inner_apply' (hv.differentiable (by simp) x)
      (hw.differentiable (by simp) x)]

/-- Integration by parts for a gradient. -/
lemma integral_gradient_inner {q : Plane → ℝ} {w : Plane → Plane} (hq : ContDiff ℝ ∞ q)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport q ∨ HasCompactSupport w) :
    ∫ x, (⟪gradient q x, w x⟫_ℝ + q x * divergence w x) = 0 := by
  have hZ : ContDiff ℝ ∞ fun x => q x • w x := hq.smul hw
  have hsupp : HasCompactSupport fun x => q x • w x := by
    rcases hc with hc | hc
    · exact hc.mono fun x hx => by
        simp only [Function.mem_support] at hx ⊢; intro h; simp [h] at hx
    · exact hc.mono fun x hx => by
        simp only [Function.mem_support] at hx ⊢; intro h; simp [h] at hx
  rw [← integral_divergence_eq_zero (hZ.of_le (by simp)) hsupp]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [divergence_smul (hq.differentiable (by simp) x) (hw.differentiable (by simp) x),
    fderiv_eq_inner_gradient]

lemma contDiff_divergence {w : Plane → Plane} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (divergence w) := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun x => fderiv ℝ w x (basisVec i) i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp
      ((hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  exact (h 0).add (h 1)

lemma contDiff_vorticity {w : Plane → Plane} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (vorticity w) := by
  have h : ∀ i j : Fin 2, ContDiff ℝ ∞ fun x => fderiv ℝ w x (basisVec i) j := fun i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).contDiff.comp
      ((hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  exact (h 0 1).sub (h 1 0)

lemma abs_vorticity_le (w : Plane → Plane) (x : Plane) :
    |vorticity w x| ≤ 2 * ‖fderiv ℝ w x‖ := by
  have h : ∀ i j : Fin 2, |fderiv ℝ w x (basisVec i) j| ≤ ‖fderiv ℝ w x‖ := fun i j =>
    (norm_apply_le _ j).trans (((fderiv ℝ w x).le_opNorm _).trans (by rw [norm_basisVec, mul_one]))
  unfold vorticity
  refine (abs_sub _ _).trans ?_
  linarith [h 0 1, h 1 0]

lemma divergence_gradient {N : Plane → ℝ} (hN : ContDiff ℝ ∞ N) (x : Plane) :
    divergence (gradient N) x = Δ N x := by
  have hd := (contDiff_gradient hN).differentiable (by simp) x
  rw [laplacian_eq_sum_secondPartial (hN.of_le two_le_infty), Fin.sum_univ_two]
  unfold divergence
  rw [fderiv_apply_coord hd, fderiv_apply_coord hd]
  simp only [gradient_apply]; rfl

lemma inner_fderiv_gradient {N : Plane → ℝ} (hN : ContDiff ℝ ∞ N) (x v : Plane) :
    ⟪v, fderiv ℝ (gradient N) x v⟫_ℝ = ∑ i, ∑ j, v i * v j * secondPartial i j N x := by
  have hd := (contDiff_gradient hN).differentiable (by simp) x
  have h : ∀ j : Fin 2, fderiv ℝ (gradient N) x v j
      = v 0 * secondPartial 0 j N x + v 1 * secondPartial 1 j N x := by
    intro j
    rw [fderiv_apply_coord hd]
    simp only [gradient_apply]
    conv_lhs => rw [eq_sum_basisVec v]
    rw [map_add, map_smul, map_smul]; rfl
  rw [inner_eq, h, h]
  simp only [Fin.sum_univ_two]; ring

lemma weaklyDivergenceFree_of_smooth {v : Plane → Plane} (hv : ContDiff ℝ ∞ v)
    (hdiv : ∀ x, divergence v x = 0) : WeaklyDivergenceFree v := by
  intro φ hφ hc
  rw [← integral_gradient_inner hφ hv (Or.inl hc)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [hdiv x, mul_zero, add_zero, fderiv_eq_inner_gradient]

lemma hasWeakVorticity_of_smooth {v : Plane → Plane} (hv : ContDiff ℝ ∞ v) :
    HasWeakVorticity v (vorticity v) := by
  refine ⟨(contDiff_vorticity hv).continuous.locallyIntegrable, fun φ hφ hc => ?_⟩
  have hw : ContDiff ℝ ∞ fun x => -perp (v x) := (perpL.contDiff.comp hv).neg
  have h1 := integral_gradient_inner hφ hw (Or.inl hc)
  have h2 : ∀ x, ⟪gradient φ x, -perp (v x)⟫_ℝ + φ x * divergence (fun x => -perp (v x)) x
      = ⟪v x, perp (gradient φ x)⟫_ℝ + vorticity v x * φ x := by
    intro x
    have hd := hv.differentiable (by simp) x
    have hd' : HasFDerivAt (fun x => -perp (v x)) (-(perpL.comp (fderiv ℝ v x))) x :=
      (perpL.hasFDerivAt.comp x hd.hasFDerivAt).neg
    unfold divergence vorticity
    rw [hd'.fderiv, inner_eq, inner_eq]
    simp; ring
  simp_rw [h2] at h1
  have i1 : Integrable fun x => ⟪v x, perp (gradient φ x)⟫_ℝ :=
    ((hv.continuous.inner (perpL.continuous.comp (contDiff_gradient hφ).continuous))
      ).integrable_of_hasCompactSupport ((hc.fderiv (𝕜 := ℝ)).mono fun x hx => by
        simp only [Function.mem_support] at hx ⊢
        intro h; apply hx; simp [gradient, h])
  have i2 : Integrable fun x => vorticity v x * φ x :=
    ((contDiff_vorticity hv).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  rw [integral_add i1 i2] at h1
  linarith

/-! ### The canonical pressure -/

/-- The pressure of a smooth compactly supported solution is the canonical one. -/
theorem CompactEuler.isCanonicalPressure {r : ℝ} {W : ℝ → Plane → Plane} {q φ : ℝ → Plane → ℝ}
    (h : CompactEuler r W q φ) (t : ℝ) : IsCanonicalPressure (W t) (q t) := by
  have hW : ∀ s, ContDiff ℝ ∞ (W s) := fun s => contDiff_slice h.solution.smooth_velocity s
  have hq : ContDiff ℝ ∞ (q t) := contDiff_slice h.solution.smooth_pressure t
  have hWc : ∀ s, HasCompactSupport (W s) := fun s =>
    hasCompactSupport_of_norm fun x hx => (h.support s x hx).1
  have hqc : HasCompactSupport (q t) := hasCompactSupport_of_norm fun x hx => (h.support t x hx).2.1
  refine ⟨hq.continuous.locallyIntegrable, fun N hN _ _ _ => ?_⟩
  have hZ : ContDiff ℝ ∞ (gradient N) := contDiff_gradient hN
  -- the time derivative does not contribute
  have h1 : ∫ x, ⟪deriv (fun s => W s x) t, gradient N x⟫_ℝ = 0 := by
    have hG : ContDiff ℝ ∞ fun z : ℝ × Plane => ⟪W z.1 z.2, gradient N z.2⟫_ℝ :=
      h.solution.smooth_velocity.inner ℝ (hZ.comp contDiff_snd)
    have h2 := hasDerivAt_integral_slice hG (r := r)
      (fun s x hx => by simp [(h.support s x hx).1]) t
    have h3 : (fun s => ∫ x, ⟪W s x, gradient N x⟫_ℝ) = fun _ => 0 := by
      funext s
      have h4 := integral_gradient_inner hN (hW s) (Or.inr (hWc s))
      rw [← h4]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [h.solution.divergence_free s x, mul_zero, add_zero, real_inner_comm]
    simp only at h2
    rw [h3] at h2
    have h5 := h2.unique (hasDerivAt_const t (0 : ℝ))
    rw [← h5]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hd := (hasDerivAt_slice (h.solution.smooth_velocity.differentiable (by simp)
      (t, x))).differentiableAt
    exact (((hd.hasDerivAt).inner ℝ (hasDerivAt_const t (gradient N x))).deriv.trans
      (by simp)).symm
  have h6 := integral_gradient_inner hq hZ (Or.inl hqc)
  have h7 := integral_inner_transport (hW t) hZ (h.solution.divergence_free t) (Or.inl (hWc t))
  have cW := (hW t).continuous
  have cZ := hZ.continuous
  have cDW : Continuous fun x => fderiv ℝ (W t) x (W t x) :=
    ((hW t).continuous_fderiv (by simp)).clm_apply cW
  have cDZ : Continuous fun x => fderiv ℝ (gradient N) x (W t x) :=
    (hZ.continuous_fderiv (by simp)).clm_apply cW
  have cWt : Continuous fun x => deriv (fun s => W s x) t :=
    (contDiff_slice (contDiff_fderiv_time h.solution.smooth_velocity) t).continuous
  have sW : ∀ x, r < ‖x‖ → W t x = 0 := fun x hx => (h.support t x hx).1
  have i1 : Integrable fun x => ⟪fderiv ℝ (W t) x (W t x), gradient N x⟫_ℝ :=
    (cDW.inner cZ).integrable_of_hasCompactSupport
      (hasCompactSupport_of_norm (r := r) fun x hx => by simp [sW x hx])
  have i2 : Integrable fun x => ⟪W t x, fderiv ℝ (gradient N) x (W t x)⟫_ℝ :=
    (cW.inner cDZ).integrable_of_hasCompactSupport
      (hasCompactSupport_of_norm (r := r) fun x hx => by simp [sW x hx])
  have i3 : Integrable fun x => ⟪deriv (fun s => W s x) t, gradient N x⟫_ℝ :=
    (cWt.inner cZ).integrable_of_hasCompactSupport (hasCompactSupport_of_norm (r := r)
      fun x hx => by
      rw [show (fun s => W s x) = fun _ => 0 from funext fun s => (h.support s x hx).1,
        deriv_const, inner_zero_left])
  have i4 : Integrable fun x => q t x * Δ N x := by
    have : (fun x => q t x * Δ N x) = fun x => q t x * divergence (gradient N) x :=
      funext fun x => by rw [divergence_gradient hN]
    rw [this]
    exact (hq.continuous.mul (contDiff_divergence hZ).continuous).integrable_of_hasCompactSupport
      hqc.mul_right
  have i5 : Integrable fun x => ⟪gradient (q t) x, gradient N x⟫_ℝ := by
    have : (fun x => ⟪gradient (q t) x, gradient N x⟫_ℝ)
        = fun x => -(⟪deriv (fun s => W s x) t, gradient N x⟫_ℝ
          + ⟪fderiv ℝ (W t) x (W t x), gradient N x⟫_ℝ) := by
      funext x
      rw [← inner_add_left, h.solution.momentum t x, inner_neg_left, neg_neg]
    rw [this]; exact (i3.add i1).neg
  simp_rw [divergence_gradient hN] at h6
  rw [integral_add i5 i4] at h6
  rw [integral_add i1 i2] at h7
  have h8 : ∫ x, ⟪gradient (q t) x, gradient N x⟫_ℝ
      = -((∫ x, ⟪deriv (fun s => W s x) t, gradient N x⟫_ℝ)
        + ∫ x, ⟪fderiv ℝ (W t) x (W t x), gradient N x⟫_ℝ) := by
    rw [← integral_add i3 i1, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← inner_add_left, h.solution.momentum t x, inner_neg_left, neg_neg]
  have h9 : ∫ x, ⟪W t x, fderiv ℝ (gradient N) x (W t x)⟫_ℝ
      = ∑ i, ∑ j, ∫ x, W t x i * W t x j * secondPartial i j N x := by
    simp_rw [inner_fderiv_gradient hN]
    have i6 : ∀ i j : Fin 2, Integrable fun x => W t x i * W t x j * secondPartial i j N x := by
      intro i j
      have c1 : ∀ k : Fin 2, Continuous fun x => W t x k := fun k =>
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).continuous.comp cW
      have c2 : Continuous (secondPartial i j N) :=
        ((((hN.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous_fderiv
          (by simp)).clm_apply continuous_const)
      exact (((c1 i).mul (c1 j)).mul c2).integrable_of_hasCompactSupport
        (hasCompactSupport_of_norm (r := r) fun x hx => by simp [sW x hx])
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i6 i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => i6 i j
  linarith

/-! ### The equation in the sense of distributions -/

/-- A smooth solution satisfies the integral identity on `[0,∞) × ℝ²` for every smooth test field
with compact support. -/
theorem weak_identity {u : ℝ → Plane → Plane} {p : ℝ → Plane → ℝ} (h : IsSmoothEulerSolution u p)
    {ψ : ℝ × Plane → Plane} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ z in Ioi (0 : ℝ) ×ˢ (univ : Set Plane),
        (⟪u z.1 z.2, deriv (fun s => ψ (s, z.2)) z.1⟫_ℝ
          + ⟪u z.1 z.2, fderiv ℝ (fun y => ψ (z.1, y)) z.2 (u z.1 z.2)⟫_ℝ
          + p z.1 z.2 * divergence (fun y => ψ (z.1, y)) z.2)
      = -∫ x, ⟪u 0 x, ψ (0, x)⟫_ℝ := by
  obtain ⟨R, hR0, hR⟩ := exists_cylinder hc
  have hu : ∀ s, ContDiff ℝ ∞ (u s) := fun s => contDiff_slice h.smooth_velocity s
  have hp : ∀ s, ContDiff ℝ ∞ (p s) := fun s => contDiff_slice h.smooth_pressure s
  have hψs : ∀ s, ContDiff ℝ ∞ fun y => ψ (s, y) := fun s => contDiff_slice hψ s
  have hψc : ∀ s, HasCompactSupport fun y => ψ (s, y) := fun s =>
    hasCompactSupport_of_norm fun x hx => hR s x (Or.inr hx)
  set I : ℝ × Plane → ℝ := fun z => ⟪u z.1 z.2, deriv (fun s => ψ (s, z.2)) z.1⟫_ℝ
          + ⟪u z.1 z.2, fderiv ℝ (fun y => ψ (z.1, y)) z.2 (u z.1 z.2)⟫_ℝ
          + p z.1 z.2 * divergence (fun y => ψ (z.1, y)) z.2 with hI
  -- the integrand is continuous with compact support
  have hfs : ∀ (z : ℝ × Plane) (v : Plane),
      fderiv ℝ (fun y => ψ (z.1, y)) z.2 v = fderiv ℝ ψ z (0, v) := fun z v =>
    fderiv_slice (hψ.differentiable (by simp) (z.1, z.2)) v
  have hIc : Continuous I := by
    have c1 : Continuous fun z : ℝ × Plane => u z.1 z.2 := h.smooth_velocity.continuous
    have c2 := (contDiff_fderiv_time hψ).continuous
    have c3 : ∀ v : ℝ × Plane → Plane, Continuous v →
        Continuous fun z : ℝ × Plane => fderiv ℝ (fun y => ψ (z.1, y)) z.2 (v z) := by
      intro v hv
      simp_rw [hfs]
      exact (hψ.continuous_fderiv (by simp)).clm_apply (continuous_const.prodMk hv)
    have c4 : Continuous fun z : ℝ × Plane => divergence (fun y => ψ (z.1, y)) z.2 := by
      unfold divergence
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp
        (c3 _ continuous_const)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp (c3 _ continuous_const))
    exact ((c1.inner c2).add (c1.inner (c3 _ c1))).add (h.smooth_pressure.continuous.mul c4)
  have hIsupp : HasCompactSupport I := by
    refine hc.mono' fun z hz => ?_
    by_contra hcon
    apply hz
    have hev : ψ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hcon
    have e1 : fderiv ℝ ψ z = 0 := by rw [hev.fderiv_eq]; simp
    have e2 : deriv (fun s => ψ (s, z.2)) z.1 = 0 := by
      rw [(hasDerivAt_slice (hψ.differentiable (by simp) (z.1, z.2))).deriv]
      change fderiv ℝ ψ z (1, 0) = 0
      rw [e1]; simp
    rw [hI]
    simp only [divergence, hfs, e1, e2]; simp
  have hIint : Integrable I := hIc.integrable_of_hasCompactSupport hIsupp
  -- the slices
  have hG : ContDiff ℝ ∞ fun z : ℝ × Plane => ⟪u z.1 z.2, ψ z⟫_ℝ := h.smooth_velocity.inner ℝ hψ
  have hslice : ∀ t, ∫ x, I (t, x) = ∫ x, deriv (fun s => ⟪u s x, ψ (s, x)⟫_ℝ) t := by
    intro t
    have hZ : ContDiff ℝ ∞ fun x => ⟪u t x, ψ (t, x)⟫_ℝ • u t x + p t x • ψ (t, x) :=
      (((hu t).inner ℝ (hψs t)).smul (hu t)).add ((hp t).smul (hψs t))
    have hZc : HasCompactSupport fun x => ⟪u t x, ψ (t, x)⟫_ℝ • u t x + p t x • ψ (t, x) :=
      hasCompactSupport_of_norm (r := R) fun x hx => by simp [hR t x (Or.inr hx)]
    have hpt : ∀ x, I (t, x) - deriv (fun s => ⟪u s x, ψ (s, x)⟫_ℝ) t
        = divergence (fun x => ⟪u t x, ψ (t, x)⟫_ℝ • u t x + p t x • ψ (t, x)) x := by
      intro x
      have d1 := (hu t).differentiable (by simp) x
      have d2 := (hψs t).differentiable (by simp) x
      have d3 := (hp t).differentiable (by simp) x
      have d4 := ((hu t).inner ℝ (hψs t)).differentiable (by simp) x
      have e1 : divergence (fun x => ⟪u t x, ψ (t, x)⟫_ℝ • u t x + p t x • ψ (t, x)) x
          = divergence (fun x => ⟪u t x, ψ (t, x)⟫_ℝ • u t x) x
            + divergence (fun x => p t x • ψ (t, x)) x := by
        exact divergence_add (d4.smul d1) (d3.smul d2)
      rw [e1, divergence_smul d4 d1, divergence_smul d3 d2, h.divergence_free t x, mul_zero,
        add_zero, fderiv_inner_apply' d1 d2]
      have du := (hasDerivAt_slice (h.smooth_velocity.differentiable (by simp)
        (t, x))).differentiableAt.hasDerivAt
      have dψ := (hasDerivAt_slice (hψ.differentiable (by simp) (t, x))).differentiableAt.hasDerivAt
      rw [(du.inner ℝ dψ).deriv, fderiv_eq_inner_gradient (p t)]
      have hm : deriv (fun s => u s x) t = -gradient (p t) x - fderiv ℝ (u t) x (u t x) := by
        rw [← h.momentum t x]; abel
      simp only at du ⊢
      rw [hm, hI]
      simp only [inner_sub_left, inner_neg_left]
      ring
    have i1 : Integrable fun x => I (t, x) := by
      obtain ⟨R₁, -, hR₁⟩ := exists_cylinder hIsupp
      exact (hIc.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_norm (r := R₁) fun x hx => hR₁ t x (Or.inr hx))
    have i2 : Integrable fun x => deriv (fun s => ⟪u s x, ψ (s, x)⟫_ℝ) t := by
      refine (contDiff_slice (contDiff_fderiv_time hG) t).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_of_norm (r := R) fun x hx => ?_)
      simp only
      rw [show (fun s => ⟪u s x, ψ (s, x)⟫_ℝ) = fun _ => 0 from
        funext fun s => by rw [hR s x (Or.inr hx), inner_zero_right], deriv_const]
    rw [← sub_eq_zero, ← integral_sub i1 i2]
    simp_rw [hpt]
    exact integral_divergence_eq_zero (hZ.of_le (by simp)) hZc
  -- the fundamental theorem of calculus in time
  rw [Measure.volume_eq_prod, setIntegral_prod _ hIint.integrableOn]
  simp only [Measure.restrict_univ]
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s => ∫ x, ⟪u s x, ψ (s, x)⟫_ℝ) (∫ x, I (t, x)) t := by
    intro t _
    rw [hslice t]
    exact hasDerivAt_integral_slice hG (r := R)
      (fun s x hx => by rw [hR s x (Or.inr hx), inner_zero_right]) t
  have hlim : Tendsto (fun s => ∫ x, ⟪u s x, ψ (s, x)⟫_ℝ) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with s hs
    rw [← integral_zero Plane ℝ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [hR s x (Or.inl (hs.trans_le (le_abs_self s))), inner_zero_right]
  have hint : IntegrableOn (fun t => ∫ x, I (t, x)) (Ioi 0) :=
    (Integrable.integral_prod_left (μ := volume) (ν := volume) hIint).integrableOn
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim, zero_sub]

/-- A smooth solution with canonical pressure whose velocity and gradient are bounded on bounded
time intervals belongs to the class of Section 1.1. -/
theorem isBoundedEulerSolution_of_smooth {u : ℝ → Plane → Plane} {p : ℝ → Plane → ℝ}
    (h : IsSmoothEulerSolution u p) (hp : ∀ t, 0 ≤ t → IsCanonicalPressure (u t) (p t))
    (hb : ∀ T : ℝ, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M ∧ ‖fderiv ℝ (u t) x‖ ≤ M) :
    IsBoundedEulerSolution (u 0) u := by
  have hu : ∀ s, ContDiff ℝ ∞ (u s) := fun s => contDiff_slice h.smooth_velocity s
  refine ⟨h.smooth_velocity.continuous.aestronglyMeasurable, fun T => ?_, ?_, fun T => ?_,
    (hu 0).continuous.locallyIntegrable, fun R => ?_, p, ?_, ?_, fun ψ hψ hc hs => ?_⟩
  · obtain ⟨M, hM⟩ := hb T
    refine ⟨M, (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ae_of_all _ fun x =>
      (hM t ⟨ht.1.le, ht.2⟩ x).1)⟩
  · exact ae_of_all _ fun t => weaklyDivergenceFree_of_smooth (hu t) (h.divergence_free t)
  · obtain ⟨M, hM⟩ := hb T
    refine ⟨2 * M, (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht =>
      ⟨vorticity (u t), hasWeakVorticity_of_smooth (hu t), ae_of_all _ fun x => ?_⟩)⟩
    linarith [abs_vorticity_le (u t) x, (hM t ⟨ht.1.le, ht.2⟩ x).2]
  · have hc : Continuous fun t => ∫ x in Metric.closedBall (0 : Plane) R, ‖u t x - u 0 x‖ := by
      refine continuous_parametric_integral_of_continuous (f := fun t x => ‖u t x - u 0 x‖) ?_
        (isCompact_closedBall _ _)
      exact (h.smooth_velocity.continuous.sub ((hu 0).continuous.comp continuous_snd)).norm
    have h0 := hc.tendsto 0
    simp only [sub_self, norm_zero, integral_zero] at h0
    exact h0.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
  · exact h.smooth_pressure.continuous.locallyIntegrable
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => hp t (le_of_lt ht))
  · have h0 : ∀ x, ⟪u 0 x, ψ (0, x)⟫_ℝ = 0 := fun x => by
      rw [image_eq_zero_of_notMem_tsupport (f := ψ) (x := ((0 : ℝ), x))
        fun hx => lt_irrefl (0 : ℝ) (hs hx).1, inner_zero_right]
    rw [weak_identity h hψ hc]
    simp [h0]

end NestedVortices
