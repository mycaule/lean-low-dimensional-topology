/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReflectedOriginalGeodesics
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- The literal projection of the original own extension commutes with the
entire original half-plane cover. -/
theorem pantsNielsenExtensionProjection_halfPlaneCover (w : ℍ) :
    pantsNielsenExtensionProjection M P z ((pantsNielsenExtensionModel M P z).halfPlaneCover w) =
      M.halfPlaneCover w :=
  pantsNielsenExtensionProjection_discCover M P z (discFiniteHomeomorph.symm (halfPlaneToDisc w))

/-- Every original intrinsic full period projects to a genuine original
closed geodesic, retaining its actual complete clock, all BV prefixes and
full BV length. Projection injectivity is not assumed or asserted. -/
theorem OriginalClosedGeodesic.exists_original_pants_projection
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P z)) :
    ∃ r : OriginalClosedGeodesic M,
      (∀ t : ℝ, r.curve t = pantsNielsenExtensionProjection M P z (q.curve t)) ∧
      (∀ u : I, M.rectifiableCurveLength (originalCuffPrefixPiece r u) =
        (pantsNielsenExtensionModel M P z).rectifiableCurveLength (originalCuffPrefixPiece q u)) ∧
      r.length = q.length := by
  exact (pantsNielsenExtensionModel M P z).exists_image_original_closed_geodesic M
    (pantsNielsenExtensionProjection M P z) (IsometryEquiv.refl ℍ)
    (fun w => (pantsNielsenExtensionProjection_halfPlaneCover M P z w).symm) q

/-- The actual projected full traversal has the same literal matrix cover
period, not just a matching free conjugacy class. -/
theorem OriginalClosedGeodesic.covers_of_original_pants_projection
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
    (r : OriginalClosedGeodesic M)
    (hpoint : ∀ t : ℝ, r.curve t = pantsNielsenExtensionProjection M P z (q.curve t))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcov : LiZhongQC.Covers (pantsNielsenExtensionModel M P z).halfPlaneCover A q.toLoop) :
    LiZhongQC.Covers M.halfPlaneCover A r.toLoop := by
  obtain ⟨γ, hγ, hproj, hend⟩ := hcov
  refine ⟨γ, hγ, ?_, hend⟩
  intro t ht
  calc
    M.halfPlaneCover (γ t) = pantsNielsenExtensionProjection M P z
        ((pantsNielsenExtensionModel M P z).halfPlaneCover (γ t)) :=
      (pantsNielsenExtensionProjection_halfPlaneCover M P z (γ t)).symm
    _ = pantsNielsenExtensionProjection M P z (q.toLoop.2.extend t) :=
      congrArg (pantsNielsenExtensionProjection M P z) (hproj t ht)
    _ = r.toLoop.2.extend t := by
      rw [Path.extend_apply _ ht, Path.extend_apply _ ht]
      exact (hpoint t).symm

/-- The intrinsic boundary projection lies on the actual original ambient
frontier with unchanged full BV length. Distinct intrinsic copies are allowed
to have the same ambient image, as in a self-glued pants decomposition. -/
theorem OriginalClosedGeodesic.exists_original_pants_boundary_projection
    (hP : IsHyperbolicPairOfPants M P)
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
    (hq : range q.curve ⊆ frontier (pantsNielsenKernel M P z)) :
    ∃ r : OriginalClosedGeodesic M,
      (∀ t : ℝ, r.curve t = pantsNielsenExtensionProjection M P z (q.curve t)) ∧
      r.length = q.length ∧
      range r.curve = pantsNielsenExtensionProjection M P z '' range q.curve ∧
      range r.curve ⊆ frontier P := by
  obtain ⟨r, hpoint, _hprefix, hlen⟩ := q.exists_original_pants_projection M P z
  have htrace : range r.curve = pantsNielsenExtensionProjection M P z '' range q.curve := by
    rw [← range_comp]
    exact congrArg range (funext hpoint)
  refine ⟨r, hpoint, hlen, htrace, ?_⟩
  rw [htrace]
  exact (image_mono hq).trans (pantsNielsenExtensionProjection_frontier_subset M P z hP)

end LowDimensionalTopology.Geometry.Surfaces
