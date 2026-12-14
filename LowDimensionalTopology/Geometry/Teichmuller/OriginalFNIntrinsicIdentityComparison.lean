/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsModelSeedComparison
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic

/-! Compare two actual intrinsic pants records over the same physical
component, with arbitrary ambient models, seeds and given own-extension
uniformizations. Every original projection point and both entire kernels
are retained, and the true covering isometry applies to the specified
models. Matching the prescribed cuff-copy labels remains a separate step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M N : HyperbolicSurfaceModel R} {C : Set X}
    {cuffM : Fin 3 → OriginalClosedGeodesic M} {cuffN : Fin 3 → OriginalClosedGeodesic N}

/-- The specified projection of an intrinsic pants record is the literal
canonical whole extension projection, since its full disk-cover square
already specifies every actual point. -/
theorem OriginalFNIntrinsicPants.projection_eq_canonical
    (D : OriginalFNIntrinsicPants M C cuffM) (x : D.Extension) :
    D.projection x = pantsNielsenExtensionProjection M C D.seed x := by
  obtain ⟨u, rfl⟩ := mobiusDomainProjection_surjective (pantsNielsenExtensionDomain M C D.seed) x
  exact D.projection_eq u

/-- Two actual intrinsic pants records over the same physical component
have a whole analytic identity comparison, independent of both ambient
models, both seed choices and their given own-extension uniformizations.
The original ambient projection commutes at every point. No equality of
prescribed intrinsic cuff labels is asserted by this geometric comparison. -/
theorem OriginalFNIntrinsicPants.exists_same_component_identity_comparison
    (D : OriginalFNIntrinsicPants M C cuffM) (E : OriginalFNIntrinsicPants N C cuffN) :
    ∃ F : D.Extension ≃ₜ E.Extension,
      RiemannAnalyticMap D.riemannSurface.toRiemannAtlas E.riemannSurface.toRiemannAtlas F ∧
      (∀ x, E.projection (F x) = D.projection x) ∧
      F '' D.kernel = E.kernel ∧ F '' closure D.kernel = closure E.kernel ∧
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (∀ u, E.model.halfPlaneCover (A • u) = F (D.model.halfPlaneCover u)) ∧
        ∀ x y, E.model.distance (F x) (F y) = D.model.distance x y := by
  obtain ⟨F, hFa, hp, hK, hcl, _A, _hcover, _hmetric⟩ :=
    pantsNielsenModelSeedChange_exists_analytic_isometry M N C D.pants.isPathConnected D.seed E.seed
  have hproj (x : D.Extension) : E.projection (F x) = D.projection x :=
    (E.projection_eq_canonical (F x)).trans ((hp x).trans (D.projection_eq_canonical x).symm)
  obtain ⟨A, hA⟩ := D.model.exists_analyticHomeomorph_realSL E.model F hFa
  exact ⟨F, hFa, hproj, hK, hcl, A, hA, D.model.analyticHomeomorph_distance E.model F hFa⟩

end LowDimensionalTopology.Geometry.Teichmuller
