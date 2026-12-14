module
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalIntrinsicVariationMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsData
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalModelCoreArea
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexLengthMetric
public import Mathlib.Analysis.Convex.Topology

/-! Actual topology and metric comparisons for the given completed pants.
Only the intrinsic BV distance and the supplied core equivalence are used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Complex.UnitDisc unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian
open LowDimensionalTopology.Unproved.Teichmuller

private def borderedHalfPlaneComplexHomeomorph :
    originalBorderedHalfPlane ≃ₜ {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} where
  toFun z := ⟨z.val, z.property, z.val.im_pos⟩
  invFun z := ⟨⟨z.val, z.property.2⟩, z.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (UpperHalfPlane.continuous_coe.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    continuous_subtype_val).subtype_mk _)

/-- The actual geodesic half-plane charts give local connectedness, including
the retained boundary points. -/
theorem OriginalCompleteGeodesicBoundaryMetric.locallyConnectedSpace
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) : LocallyConnectedSpace S := by
  have hQ : Convex ℝ {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} :=
    (convex_halfSpace_re_ge 0).inter (convex_halfSpace_im_gt 0)
  let := hQ.locallyPathConnectedSpace ℂ
  let := borderedHalfPlaneComplexHomeomorph.locallyConnectedSpace
  let E (x : S) := (G.cover x).choose
  let : ChartedSpace originalBorderedHalfPlane S :=
    { atlas := G.charts
      chartAt := E
      mem_chart_source := fun x => (G.cover x).choose_spec.2
      chart_mem_atlas := fun x => (G.cover x).choose_spec.1 }
  exact ChartedSpace.locallyConnectedSpace originalBorderedHalfPlane S

/-- Every actual cut component is open in the unchanged original carrier. -/
theorem OriginalFiniteCompletedPants.isOpen_piece
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    {G : OriginalCompleteGeodesicBoundaryMetric U A} (P : OriginalFiniteCompletedPants G)
    (j : HubbardPieceIndex P.curves) : IsOpen j.val := by
  let := G.locallyConnectedSpace
  obtain ⟨x, hx, hj⟩ := j.property
  rw [← hj]
  apply IsOpen.connectedComponentIn
  simpa only [sUnion_singleton] using (isClosed_closure (s := hubbardCurveUnion P.curves)).isOpen_compl

namespace OriginalGeneralizedPantsModel

/-- The original whole quotient attached to the same standard pants group. -/
abbrev model (m : OriginalGeneralizedPantsModel) :=
  threeBoundaryQuotientModel m.disc m.no_elliptic

set_option backward.isDefEq.respectTransparency false in
/-- The entire preimage of the original closed core is genuinely convex. -/
theorem core_preimage_hConvex (m : OriginalGeneralizedPantsModel) :
    HConvex (m.model.halfPlaneCover ⁻¹' threeBoundaryClosedCore m.disc m.non_elementary) := by
  let C := fuchsianNielsenCore m.disc m.non_elementary
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  have hpre : m.model.discCover ⁻¹' threeBoundaryClosedCore m.disc m.non_elementary = closure C := by
    change mobiusDomainProjection m.disc.domain ⁻¹' _ = _
    rw [← closure_threeBoundaryOpenCore,
      (mobiusDomainProjection_isOpenQuotientMap m.disc.domain).isOpenMap.preimage_closure_eq_closure_preimage
        (mobiusDomainProjection_isOpenQuotientMap m.disc.domain).continuous,
      preimage_threeBoundaryOpenCore]
  change HConvex (E ⁻¹' (m.model.discCover ⁻¹' threeBoundaryClosedCore m.disc m.non_elementary))
  rw [hpre]
  apply (hConvex_iff_cayley_discHConvex _).mpr
  have hmap : (fun z : ℍ => discFiniteHomeomorph (E z)) = halfPlaneToDisc := by
    funext z
    exact discFiniteHomeomorph.apply_symm_apply _
  have him : halfPlaneToDisc '' (E ⁻¹' closure C) = discFiniteHomeomorph '' closure C := by
    have h := congrArg (Set.image discFiniteHomeomorph) (E.image_preimage (closure C))
    erw [image_image] at h
    rwa [hmap] at h
  rw [him, discFiniteHomeomorph.image_closure]
  exact (fuchsianNielsenCore_convex m.disc m.non_elementary).closure

/-- The prescribed core length infimum is the genuine quotient point metric. -/
theorem lengthInf_eq_distance (m : OriginalGeneralizedPantsModel) (a b : m.Core) :
    m.lengthInf a b = ENNReal.ofReal (m.model.distance a.val b.val) :=
  m.model.hubbardPieceLengthInf_eq_distance_of_hConvex_preimage _ m.core_preimage_hConvex a b

local instance (m : OriginalGeneralizedPantsModel) :
    MeasurableSpace (MobiusDomainQuotient m.disc.domain) := borel _
local instance (m : OriginalGeneralizedPantsModel) :
    BorelSpace (MobiusDomainQuotient m.disc.domain) := ⟨rfl⟩

/-- The same closed core of every given generalized pants model has finite
actual quotient area, including every retained cuff. -/
theorem areaMeasure_core_lt_top (m : OriginalGeneralizedPantsModel) :
    m.model.areaMeasure (threeBoundaryClosedCore m.disc m.non_elementary) < ⊤ := by
  exact m.model.areaMeasure_modelConvexCore_lt_top m.non_elementary m.finitely_generated

end OriginalGeneralizedPantsModel
end LowDimensionalTopology.Geometry.Surfaces
