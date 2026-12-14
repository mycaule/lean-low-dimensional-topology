/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCopyChamberContinuation
public import Mathlib.Analysis.Convex.PathConnected

/-! A literal copy's entire actual chamber is constant along the whole
positively normalized cuff axis. A genuine logarithmic-height path is
constructed on that axis and lifted through the same original cuff map.
Thus selected seam feet can be compared at one common cuff-axis point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

set_option maxHeartbeats 800000 in
/-- Moving the original cuff point along its same complete normalized
axis does not change the entire actual chamber of its prescribed copy. -/
theorem OriginalFNRealization.copyChamber_eq_on_normalized_axis
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) (c : Fin 2)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (x₀ x₁ : range (D.cuff j).curve) (u₀ u₁ : extendedUnitDisc)
    (hu₀ : M.discCover u₀ = x₀.val) (hu₁ : M.discCover u₁ = x₁.val)
    (haxis₀ : (Q • originalSLDiscCoordinate.symm u₀).re = 0)
    (haxis₁ : (Q • originalSLDiscCoordinate.symm u₁).re = 0) :
    (D.copyChamber j x₀ u₀ hu₀ c).val = (D.copyChamber j x₁ u₁ hu₁ c).val := by
  let E : extendedUnitDisc ≃ₜ ℍ :=
    originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)
  have hparam (z : ℍ) (hz : z.re = 0) : imaginaryAxisParam (Real.log z.im) = z := by
    apply UpperHalfPlane.ext_re_im
    · simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re] using hz.symm
    · exact Real.exp_log z.im_pos
  have h₀ : imaginaryAxisParam (Real.log (E u₀).im) = E u₀ := hparam _ haxis₀
  have h₁ : imaginaryAxisParam (Real.log (E u₁).im) = E u₁ := hparam _ haxis₁
  let l := Path.segment (Real.log (E u₀).im) (Real.log (E u₁).im)
  let p : Path u₀ u₁ :=
    { toContinuousMap := ⟨fun t => E.symm (imaginaryAxisParam (l t)),
        E.symm.continuous.comp (imaginaryAxisParam_isometry.continuous.comp l.continuous)⟩
      source' := by
        change E.symm (imaginaryAxisParam (l 0)) = u₀
        rw [l.source, h₀, E.symm_apply_apply]
      target' := by
        change E.symm (imaginaryAxisParam (l 1)) = u₁
        rw [l.target, h₁, E.symm_apply_apply] }
  apply D.copyChamber_eq_along_cuff_lift j c x₀ x₁ u₀ u₁ hu₀ hu₁ p
  intro t
  have htrace := (D.cuff j).trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA
  have hm : LiZhongQC.adjustProjection M.halfPlaneCover Q (imaginaryAxisParam (l t)) ∈
      range (D.cuff j).curve := htrace.symm.le ⟨imaginaryAxisParam (l t), rfl, rfl⟩
  exact hm

end LowDimensionalTopology.Geometry.Teichmuller
