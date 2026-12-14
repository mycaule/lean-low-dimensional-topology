/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedAxisOrientation

/-! The prescribed full BV phase in actual positive cuff frames, and its
transport by an actual positive real dilation. Original singular continuous
clocks and the entire original period are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The literal full BV phase equals the logarithmic height difference in
any given positive normalizer of the same original oriented full period. -/
theorem originalCuff_phase_eq_normalized_log_heights
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQ : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (a b : range q.curve) (u v : ℍ) (hu : u.re = 0) (hv : v.re = 0)
    (hua : LiZhongQC.adjustProjection M.halfPlaneCover Q u = a.val)
    (hvb : LiZhongQC.adjustProjection M.halfPlaneCover Q v = b.val) :
    originalCuffTwistPhase q hq a b =
      Circle.exp (2 * Real.pi / q.length.toReal * (Real.log v.im - Real.log u.im)) := by
  obtain ⟨κ, hκc, hκm, _hκs, hproj, hper⟩ :=
    original_positive_normalized_cuff_clock q hp A Q s hs hA hcov hQ
  let n := Matrix.SpecialLinearGroup.mapGL ℝ Q
  have hn : 0 < n.val.det := by
    simpa only [n, ← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one] using (show (0 : ℝ) < 1 from zero_lt_one)
  have hh := originalCuffTwistPhase_of_normalized_native_feet q hq n hn hκc hκm hproj hper
    a b (Q⁻¹ • u) (Q⁻¹ • v)
    (by simpa only [n, Matrix.SpecialLinearGroup.mapGL_smul, smul_inv_smul] using hu)
    (by simpa only [n, Matrix.SpecialLinearGroup.mapGL_smul, smul_inv_smul] using hv) hua hvb
  simpa only [n, Matrix.SpecialLinearGroup.mapGL_smul, smul_inv_smul] using hh

/-- Positive normalized dilation preserves the actual ordered full BV
phase. The source and target feet are specified by their genuine covering
coordinates; the dilation offset cancels from their logarithmic difference. -/
theorem originalCuff_phases_eq_of_normalized_dilation
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {N : HyperbolicSurfaceModel S.toRiemannSurface}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    {Γ Δ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (hp' : let := S.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Δ N.halfPlaneCover)
    (A Q A' Q' : Deck) (s s' : ℝ) (hs : 0 < s) (hs' : 0 < s')
    (hA : A ∈ Γ) (hA' : A' ∈ Δ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hcov' : LiZhongQC.Covers N.halfPlaneCover A' r.toLoop)
    (hQ : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (hQ' : realSLMobius (Q' * A' * Q'⁻¹) = realSLMobius (hLogDilationSL s'))
    (hlen : q.length = r.length) (B : Deck) (d : ℝ)
    (hB : ∀ z : ℍ, ((B • z : ℍ) : ℂ) = (Real.exp d : ℂ) * z)
    (a₀ a₁ : range q.curve) (b₀ b₁ : range r.curve)
    (u₀ u₁ : ℍ) (hu₀ : u₀.re = 0) (hu₁ : u₁.re = 0)
    (ha₀ : LiZhongQC.adjustProjection M.halfPlaneCover Q u₀ = a₀.val)
    (ha₁ : LiZhongQC.adjustProjection M.halfPlaneCover Q u₁ = a₁.val)
    (hb₀ : LiZhongQC.adjustProjection N.halfPlaneCover Q' (B • u₀) = b₀.val)
    (hb₁ : LiZhongQC.adjustProjection N.halfPlaneCover Q' (B • u₁) = b₁.val) :
    originalCuffTwistPhase q hq a₀ a₁ = originalCuffTwistPhase r hr b₀ b₁ := by
  have haxis (z : ℍ) (hz : z.re = 0) : (B • z).re = 0 := by
    have hh := congrArg Complex.re (hB z)
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      UpperHalfPlane.coe_re, hz, mul_zero] using hh
  have hlog (z : ℍ) : Real.log (B • z).im = d + Real.log z.im := by
    have hh := congrArg Complex.im (hB z)
    have hi : (B • z).im = Real.exp d * z.im := by
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        UpperHalfPlane.coe_im] using hh
    rw [hi, Real.log_mul (Real.exp_ne_zero d) z.im_ne_zero, Real.log_exp]
  rw [originalCuff_phase_eq_normalized_log_heights q hq hp A Q s hs hA hcov hQ
    a₀ a₁ u₀ u₁ hu₀ hu₁ ha₀ ha₁,
    originalCuff_phase_eq_normalized_log_heights r hr hp' A' Q' s' hs' hA' hcov' hQ'
      b₀ b₁ (B • u₀) (B • u₁) (haxis u₀ hu₀) (haxis u₁ hu₁) hb₀ hb₁, hlen, hlog, hlog]
  congr 2
  ring

end LowDimensionalTopology.Geometry.Teichmuller
