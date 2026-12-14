/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoveringModelTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLifting

/-! Transport the whole chosen-lift extension through an actual analytic
change of the ambient target. Its exact stabilizer quotient, original
complex atlas, open and closed kernels, and every original projection point
are transported together. The native SL lift is produced internally. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- An actual whole analytic target change transports the entire original
chosen-component extension, with its literal projection square and its
actual SL covering square. No component, stabilizer or lift certificate
is imposed on the caller. -/
theorem HyperbolicSurfaceModel.exists_analytic_pantsExtension_transport
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (P : Set X) (z : M.discCover ⁻¹' P) (E : X ≃ₜ Y)
    (hE : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas E) :
    ∃ (w : N.discCover ⁻¹' (E '' P))
      (F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension N (E '' P) w)
      (A : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (∀ u, N.halfPlaneCover (A • u) = E (M.halfPlaneCover u)) ∧
      (∀ u, (pantsNielsenExtensionModel N (E '' P) w).halfPlaneCover (A • u) =
        F ((pantsNielsenExtensionModel M P z).halfPlaneCover u)) ∧
      RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
        (pantsNielsenExtensionRiemannSurface N (E '' P) w).toRiemannAtlas F ∧
      F '' pantsNielsenKernel M P z = pantsNielsenKernel N (E '' P) w ∧
      F '' closure (pantsNielsenKernel M P z) = closure (pantsNielsenKernel N (E '' P) w) ∧
      ∀ p, pantsNielsenExtensionProjection N (E '' P) w (F p) =
        E (pantsNielsenExtensionProjection M P z p) := by
  obtain ⟨A, hA⟩ := M.exists_analyticHomeomorph_realSL N E hE
  let f := originalSLDiscHomeomorph A
  have hf (u : extendedUnitDisc) : N.discCover (f u) = E (M.discCover u) := by
    obtain ⟨v, rfl⟩ := originalSLDiscCoordinate.surjective u
    rw [show f (originalSLDiscCoordinate v) = originalSLDiscCoordinate (A • v) from
      originalSLDiscHomeomorph_coordinate A v]
    exact hA v
  obtain ⟨w, F, _hw, hF, hK, hcl, hproj⟩ :=
    M.exists_crossModel_pantsExtension_transport N P (E '' P) z E f hf rfl
  let B := pantsNielsenExtensionModel M P z
  let C := pantsNielsenExtensionModel N (E '' P) w
  have hFc (u : ℍ) : C.halfPlaneCover (A • u) = F (B.halfPlaneCover u) := by
    change C.discCover (originalSLDiscCoordinate (A • u)) =
      F (B.discCover (originalSLDiscCoordinate u))
    rw [← originalSLDiscHomeomorph_coordinate]
    exact (hF (originalSLDiscCoordinate u)).symm
  have hfa : RiemannAnalyticMap discRiemannSurface.toRiemannAtlas
      discRiemannSurface.toRiemannAtlas f := by
    apply RiemannAnalyticMap.of_comp_localHomeomorph N.discCover_analytic
      N.discCover_covering.isLocalHomeomorph f.continuous
    have hcomp : N.discCover ∘ f = E ∘ M.discCover := funext hf
    rw [hcomp]
    exact hE.comp M.discCover_analytic
  have hFa : RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
      (pantsNielsenExtensionRiemannSurface N (E '' P) w).toRiemannAtlas F := by
    apply RiemannAnalyticMap.of_comp_surjective_localHomeomorph B.discCover_analytic
      B.discCover_covering.isLocalHomeomorph B.discCover_surjective F.continuous
    have hcomp : F ∘ B.discCover = C.discCover ∘ f := funext hF
    rw [hcomp]
    exact C.discCover_analytic.comp hfa
  exact ⟨w, F, A, hA, hFc, hFa, hK, hcl, hproj⟩

end LowDimensionalTopology.Geometry.Surfaces
