module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNielsenCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringAreaBound
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenCoreFiniteness
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.CosetFundamentalDomains

/-! The actual closed core of a finitely generated non-elementary original
surface model has finite quotient area. Both genuine frontiers have zero
area, so the existing open-core area estimate retains all boundary points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
namespace LowDimensionalTopology.Geometry.Surfaces
open Fuchsian Hyperbolic Mobius DiscreteGroups.Action

local instance modelCoreAreaMeasurableExtendedComplex : MeasurableSpace ExtendedComplex := borel _
local instance modelCoreAreaBorelExtendedComplex : BorelSpace ExtendedComplex := ⟨rfl⟩
local instance modelCoreAreaMeasurableExtendedUnitDisc : MeasurableSpace extendedUnitDisc := borel _
local instance modelCoreAreaBorelExtendedUnitDisc : BorelSpace extendedUnitDisc := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The whole closed core in the same original quotient has finite actual
hyperbolic area. The ambient complete surface may still have funnels. -/
theorem HyperbolicSurfaceModel.areaMeasure_modelConvexCore_lt_top
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (hNE : DiscreteGroups.IsNonElementary M.group) (hFG : M.group.FG) :
    M.areaMeasure (originalModelConvexCore M hNE) < ⊤ := by
  let D := originalHyperbolicDiscGroup M
  let C := fuchsianNielsenCore D hNE
  obtain ⟨w, hw⟩ := finite_area_exists_dirichlet_center D
  let F := dirichletDomain D w
  have hfund : IsFuchsianFundamentalDomain D F := dirichletDomain_fundamental D w hw
  have hopen : D.area (F ∩ C) ≠ ⊤ := finitelyGenerated_nielsenCoreArea_ne_top D hNE hFG hfund
  have hfrontC : D.area (frontier C) = 0 :=
    D.convex_frontier_area_zero (fuchsianNielsenCore_convex D hNE)
  have hfrontF : D.area (frontier F) ≠ ⊤ := hfund.null_frontier.trans_ne ENNReal.zero_ne_top
  have hfrontC' : D.area (frontier C) ≠ ⊤ := hfrontC.trans_ne ENNReal.zero_ne_top
  have harea : D.area (closure F ∩ closure C) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (measure_union_ne_top (measure_union_ne_top hopen hfrontF) hfrontC')
    apply measure_mono
    rintro z ⟨hzF, hzC⟩
    by_cases hF : z ∈ F
    · by_cases hC : z ∈ C
      · exact Or.inl (Or.inl ⟨hF, hC⟩)
      · exact Or.inr ⟨hzC, fun h => hC (interior_subset h)⟩
    · exact Or.inl (Or.inr ⟨hzF, fun h => hF (interior_subset h)⟩)
  obtain ⟨B, hB, _hFB, hBF⟩ := hfund.exists_fundamentalSet
  have himage : M.discCover '' (closure F ∩ closure C) = originalModelConvexCore M hNE := by
    apply subset_antisymm
    · rintro y ⟨z, ⟨_hzF, hzC⟩, rfl⟩
      exact (Set.ext_iff.mp (M.preimage_modelConvexCore hNE) z).mpr hzC
    · intro y hy
      obtain ⟨z, hz⟩ := M.discCover_surjective y
      obtain ⟨x, ⟨hxB, hxz⟩, _hunique⟩ := hB z
      have hxy : M.discCover x = y := (congrArg M.homeomorph.symm hxz).trans hz
      have hxC : x ∈ closure C := by
        apply (Set.ext_iff.mp (M.preimage_modelConvexCore hNE) x).mp
        change M.discCover x ∈ originalModelConvexCore M hNE
        rwa [hxy]
      exact ⟨x, ⟨hBF hxB, hxC⟩, hxy⟩
  have hmeas : MeasurableSet (closure F ∩ closure C) :=
    (isClosed_closure.inter isClosed_closure).measurableSet
  calc
    M.areaMeasure (originalModelConvexCore M hNE) =
        M.areaMeasure (M.discCover '' (closure F ∩ closure C)) :=
      congrArg M.areaMeasure himage.symm
    _ ≤ discHyperbolicArea (discFiniteHomeomorph '' (closure F ∩ closure C)) :=
      M.areaMeasure_discCover_image_le _ (isClosed_closure.inter isClosed_closure).measurableSet
    _ = D.area (closure F ∩ closure C) := (D.area_apply _ hmeas).symm
    _ < ⊤ := lt_top_iff_ne_top.mpr harea

end LowDimensionalTopology.Geometry.Surfaces
