/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedAxisAnchor
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsHomeomorphicTargetTransport

/-! The actual whole-disc lift is written in two specified real SL
half-plane frames. The full original cover square remains literal, and
the actual axis clock transports any axis point, including the selected
source seam foot, without an additional target-axis hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- The given whole-disc homeomorphism in the two given original real SL
half-plane coordinates, with no change to the underlying covering lift. -/
def normalizedOriginalFNDiscLift (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (Q₀ Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℍ ≃ₜ ℍ :=
  (originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q₀)).symm.trans
    (F.trans (originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)))

theorem normalizedOriginalFNDiscLift_apply
    (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (Q₀ Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    normalizedOriginalFNDiscLift F Q₀ Q z =
      Q • originalSLDiscCoordinate.symm (F (originalSLDiscCoordinate (Q₀⁻¹ • z))) := rfl

namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} {D₀ : OriginalFNRealization M inc}
    {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}

/-- The normalized actual lift retains exactly the actual original
marked covering square in both specified real SL coordinates. -/
theorem normalizedDiscLift_cover_square
    (t : OriginalFNMarkedTransport D₀ m D)
    (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hF : ∀ z, N.discCover (F z) = t.map (M.discCover z))
    (Q₀ Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    LiZhongQC.adjustProjection N.halfPlaneCover Q (normalizedOriginalFNDiscLift F Q₀ Q z) =
      t.map (LiZhongQC.adjustProjection M.halfPlaneCover Q₀ z) := by
  rw [normalizedOriginalFNDiscLift_apply]
  change N.halfPlaneCover (Q⁻¹ • (Q • originalSLDiscCoordinate.symm
    (F (originalSLDiscCoordinate (Q₀⁻¹ • z))))) = t.map (M.halfPlaneCover (Q₀⁻¹ • z))
  rw [inv_smul_smul]
  change N.discCover (originalSLDiscCoordinate (originalSLDiscCoordinate.symm
    (F (originalSLDiscCoordinate (Q₀⁻¹ • z))))) = _
  rw [originalSLDiscCoordinate.apply_symm_apply, hF]
  rfl

end OriginalFNMarkedTransport

/-- The actual whole-axis clock of the normalized lift sends every
source axis point to the same target axis, including arbitrary foot heights. -/
theorem normalizedOriginalFNDiscLift_axis_point
    (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (Q₀ Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (κ : ℝ → ℝ)
    (hκ : ∀ r, normalizedOriginalFNDiscLift F Q₀ Q (imaginaryAxisParam r) =
      imaginaryAxisParam (κ r))
    (u : extendedUnitDisc) (hu : (Q₀ • originalSLDiscCoordinate.symm u).re = 0) :
    (Q • originalSLDiscCoordinate.symm (F u)).re = 0 := by
  let z := Q₀ • originalSLDiscCoordinate.symm u
  have hz : imaginaryAxisParam (Real.log z.im) = z := by
    apply UpperHalfPlane.ext_re_im
    · simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re] using hu.symm
    · exact Real.exp_log z.im_pos
  have hh := hκ (Real.log z.im)
  rw [hz, normalizedOriginalFNDiscLift_apply] at hh
  have hsource : originalSLDiscCoordinate (Q₀⁻¹ • z) = u := by
    change originalSLDiscCoordinate (Q₀⁻¹ • (Q₀ • originalSLDiscCoordinate.symm u)) = u
    rw [inv_smul_smul, originalSLDiscCoordinate.apply_symm_apply]
  rw [hsource] at hh
  have hre := congrArg UpperHalfPlane.re hh
  simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re] using hre

end LowDimensionalTopology.Geometry.Teichmuller
