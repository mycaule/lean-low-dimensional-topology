/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoveringModelTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorNegativeCover
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeReflectionAntianalytic
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Displacement.FullDisplacementDetermination
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension

/-! The actual original mirror comparison transports the whole chosen-lift
extension. Its negative native matrix, exact cover square and original
all-atlas antianalytic quotient map are constructed together. The same map
preserves the actual kernels, closures and natural projections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
open Surfaces Hyperbolic Mobius

set_option backward.isDefEq.respectTransparency false in
theorem originalMirror_exists_pantsExtension_transport
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (N : HyperbolicSurfaceModel
      (originalMirrorNative R.toSourceClosedRS).toRiemannSurface)
    (P : Set X) (z : M.discCover ⁻¹' P) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (w : N.discCover ⁻¹' P)
      (F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension N P w),
      (∀ u, N.halfPlaneCover (A • (UpperHalfPlane.J • u)) = M.halfPlaneCover u) ∧
      (∀ u, (pantsNielsenExtensionModel N P w).halfPlaneCover (A • (UpperHalfPlane.J • u)) =
        F ((pantsNielsenExtensionModel M P z).halfPlaneCover u)) ∧
      RiemannAntianalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
        (pantsNielsenExtensionRiemannSurface N P w).toRiemannAtlas F ∧
      F '' pantsNielsenKernel M P z = pantsNielsenKernel N P w ∧
      F '' closure (pantsNielsenKernel M P z) = closure (pantsNielsenKernel N P w) ∧
      ∀ p, pantsNielsenExtensionProjection N P w (F p) =
        pantsNielsenExtensionProjection M P z p := by
  obtain ⟨A, hι⟩ := originalMirror_exists_negativeSL_cover_square R M N
  let ι : ℍ ≃ᵢ ℍ := (hGLIsometry UpperHalfPlane.J).trans (hSLIsometry A)
  let C : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let f : extendedUnitDisc ≃ₜ extendedUnitDisc := C.symm.trans (ι.toHomeomorph.trans C)
  have hf (u : extendedUnitDisc) : N.discCover (f u) = M.discCover u := by
    calc
      N.discCover (f u) = N.halfPlaneCover (A • (UpperHalfPlane.J • C.symm u)) := rfl
      _ = M.halfPlaneCover (C.symm u) := hι (C.symm u)
      _ = M.discCover u := congrArg M.discCover (C.apply_symm_apply u)
  obtain ⟨w, F, _hw, hF, hK, hcl, hproj⟩ :=
    M.exists_crossModel_pantsExtension_transport N P P z (Homeomorph.refl X) f hf (image_id P)
  have hFc (u : ℍ) : (pantsNielsenExtensionModel N P w).halfPlaneCover
      (A • (UpperHalfPlane.J • u)) = F ((pantsNielsenExtensionModel M P z).halfPlaneCover u) := by
    convert (hF (C u)).symm using 1 <;>
      first
      | rfl
      | simp only [f, Homeomorph.trans_apply, C.symm_apply_apply]; rfl
  refine ⟨A, w, F, hι, hFc, ?_, hK, hcl, hproj⟩
  exact (pantsNielsenExtensionModel M P z).antianalytic_of_negativeSL_cover_square
    (pantsNielsenExtensionModel N P w) F F.continuous A hFc

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
