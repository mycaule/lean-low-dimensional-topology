module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompleteBoundarylessModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNoFunnelFiniteArea
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ModelFundamentalGroup
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NegativeBettiNonElementary
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FinitePunctureFundamentalGroup

/-! Original finite conformal type and absence of original funnel ends
produce a genuine finite-area model on the same boundaryless carrier,
with every original metric distance and both original analytic directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
namespace LowDimensionalTopology.Geometry.Surfaces

/-- An original finite retained conformal presentation generates the actual
group of any whole hyperbolic model on the same underlying surface. -/
theorem HyperbolicSurfaceModel.group_fg_of_finite_retained_presentation
    {S : Type} [TopologicalSpace S] {R : RiemannSurface S}
    (M : HyperbolicSurfaceModel R)
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (hfinite : HasFiniteRetainedConformalPresentation U A) : M.group.FG := by
  let := R.connectedSpace
  let s : S := Classical.choice (inferInstance : Nonempty S)
  exact (M.fundamentalGroup_fg_iff s).mp (hfinite.fundamentalGroup_fg s)

set_option backward.isDefEq.respectTransparency false in
/-- The original boundaryless finite-type, negative-Betti, no-funnel data
produce finite area on an actual same-carrier hyperbolic model. Availability
of that model, its metric agreement and its group properties are conclusions. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_boundaryless_finite_area_model
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set S)ᶜ = ∅)
    (hfinite : HasFiniteRetainedConformalPresentation U A)
    (hnegative : OriginalNegativeEulerBetti S) (hno : OriginalHasNoFunnelEnds G) :
    ∃ R : RiemannSurface S, ∃ M : HyperbolicSurfaceModel R,
      @CompleteSpace S M.metricSpace.toUniformSpace ∧
      RiemannAnalyticMap R.toRiemannAtlas A
        (originalWholeInteriorHomeomorph (originalInterior_full_of_empty_boundary U hB)) ∧
      RiemannAnalyticMap A R.toRiemannAtlas
        (originalWholeInteriorHomeomorph (originalInterior_full_of_empty_boundary U hB)).symm ∧
      (∀ x y : S, M.distance x y = G.metric.dist x y) ∧
      DiscreteGroups.IsNonElementary M.group ∧ M.group.FG ∧
      (letI : MeasurableSpace S := borel _
       letI : BorelSpace S := ⟨rfl⟩
       M.areaMeasure univ < ⊤) := by
  obtain ⟨R, M, hcomplete, hforward, hbackward, hmetric⟩ :=
    G.exists_boundaryless_hyperbolic_model hB
  have hFG := M.group_fg_of_finite_retained_presentation hfinite
  have hNE := M.nonElementary_of_negative_betti hnegative
  refine ⟨R, M, hcomplete, hforward, hbackward, hmetric, hNE, hFG, ?_⟩
  let : MeasurableSpace S := borel _
  let : BorelSpace S := ⟨rfl⟩
  exact M.areaMeasure_univ_lt_top_of_originalHasNoFunnelEnds G
    (fun x y => (hmetric x y).symm) hNE hFG hno

end LowDimensionalTopology.Geometry.Surfaces
