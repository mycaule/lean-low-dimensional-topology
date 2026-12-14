module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenFunnelEnd
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringAreaBound
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenCoreFiniteness
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.Boundary.FiniteAreaPolygonSides

/-!
# Finite whole original area from a genuine full Nielsen core

Existing finite-generation core-area finiteness bounds an actual Dirichlet
interior when the core is the whole disc. Its genuine null frontier bounds
the same closed domain, and actual fundamental-set representatives show that
its closed cover image is the entire original surface. The proved general
quotient-image area bound supplies finite whole original quotient area.
The original no-funnel condition now has this actual consumer for an explicitly
given matching whole model. Model availability for a general original
bordered metric remains a separate obligation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action

local instance : MeasurableSpace ExtendedComplex := borel _
local instance : BorelSpace ExtendedComplex := ⟨rfl⟩
local instance : MeasurableSpace extendedUnitDisc := borel _
local instance : BorelSpace extendedUnitDisc := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Finite generation gives finite whole original quotient area whenever
its actual Nielsen core is the entire disc. The closed fundamental-domain
representatives and its proved null frontier supply all quotient points. -/
theorem HyperbolicSurfaceModel.areaMeasure_univ_lt_top_of_core_eq_univ
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (hNE : DiscreteGroups.IsNonElementary M.group) (hFG : M.group.FG)
    (hcore : fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE = univ) :
    M.areaMeasure univ < ⊤ := by
  let D := originalHyperbolicDiscGroup M
  obtain ⟨w, hw⟩ := finite_area_exists_dirichlet_center D
  let F : Set extendedUnitDisc := dirichletDomain D w
  have hfund : IsFuchsianFundamentalDomain D F := dirichletDomain_fundamental D w hw
  have hFarea : D.area F ≠ ⊤ := by
    have hh := finitelyGenerated_nielsenCoreArea_ne_top D hNE hFG hfund
    rwa [fuchsianNielsenCoreArea, hcore, inter_univ] at hh
  have hclosure : D.area (closure F) < ⊤ := by
    calc
      D.area (closure F) ≤ D.area F + D.area (frontier F) := by
        rw [closure_eq_self_union_frontier]
        exact measure_union_le _ _
      _ = D.area F := by rw [hfund.null_frontier, add_zero]
      _ < ⊤ := lt_top_iff_ne_top.mpr hFarea
  obtain ⟨B, hB, _hFB, hBF⟩ := hfund.exists_fundamentalSet
  have hImage : M.discCover '' closure F = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨z, hz⟩ := M.discCover_surjective y
    obtain ⟨x, ⟨hxB, hxz⟩, _hunique⟩ := hB z
    refine ⟨x, hBF hxB, ?_⟩
    exact (congrArg M.homeomorph.symm hxz).trans hz
  calc
    M.areaMeasure univ = M.areaMeasure (M.discCover '' closure F) := congrArg M.areaMeasure hImage.symm
    _ ≤ discHyperbolicArea (discFiniteHomeomorph '' closure F) :=
      M.areaMeasure_discCover_image_le (closure F) isClosed_closure.measurableSet
    _ = D.area (closure F) := (D.area_apply (closure F) isClosed_closure.measurableSet).symm
    _ < ⊤ := hclosure

set_option backward.isDefEq.respectTransparency false in
/-- The unchanged original no-funnel condition, in an actual matching whole
finitely generated model, forces finite whole original surface area. -/
theorem HyperbolicSurfaceModel.areaMeasure_univ_lt_top_of_originalHasNoFunnelEnds
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hmetric : ∀ x y : X, (letI := G.metric; dist x y) = M.distance x y)
    (hNE : DiscreteGroups.IsNonElementary M.group) (hFG : M.group.FG)
    (hno : OriginalHasNoFunnelEnds G) : M.areaMeasure univ < ⊤ :=
  M.areaMeasure_univ_lt_top_of_core_eq_univ hNE hFG
    (nielsenCore_eq_univ_of_originalHasNoFunnelEnds M G hmetric hNE hFG hno)

end LowDimensionalTopology.Geometry.Surfaces
