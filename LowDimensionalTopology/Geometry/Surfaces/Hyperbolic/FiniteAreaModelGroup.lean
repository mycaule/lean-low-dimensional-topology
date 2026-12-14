module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalInjectiveCoverArea
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.Boundary.FiniteAreaPolygonSides

/-!
# Finite generation from the actual original quotient area

A genuine Dirichlet interior is open, connected and injective under the same
original covering. The existing original area-patch formula identifies its
density area with the area of its image in the original surface. This is bounded
by the original whole-surface area. The already-proved finite-area polygon theorem
therefore supplies finite generation of this exact model group.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action

local instance finiteAreaModelSphereMeasurable : MeasurableSpace ExtendedComplex := borel _
local instance finiteAreaModelSphereBorel : BorelSpace ExtendedComplex := ⟨rfl⟩

/-- The actual original quotient area bounds the area of its genuine
Dirichlet interior, so the existing finite-area polygon theorem gives finite
generation of this exact whole model group. -/
theorem HyperbolicSurfaceModel.group_fg_of_area_lt_top
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (harea : M.areaMeasure univ < ⊤) : M.group.FG := by
  let P : UnitDiscFuchsianGroup M.group := ⟨M.invariant, M.discontinuous⟩
  obtain ⟨w, hw⟩ := finite_area_exists_dirichlet_center P
  let D := dirichletDomain P w
  have hpoly := dirichletDomain_isConvexFuchsianPolygon P w hw
  have hfund := hpoly.locallyFinite.fundamental
  have hinj : InjOn M.discCover D := by
    intro z hz v hv he
    apply hfund.eq_of_mem M.group P.domain.carrier hz hv
    exact M.homeomorph.symm.injective he
  have hmeasure : P.area D = M.areaMeasure (M.discCover '' D) := by
    rw [P.area_apply D hfund.isOpen.measurableSet,
      M.areaMeasure_discCover_image_of_injOn D hfund.isOpen hfund.isConnected hinj]
    rfl
  exact finite_area_polygon_group_finitelyGenerated hpoly
    (ne_of_lt (hmeasure ▸ (measure_mono (subset_univ _)).trans_lt harea))

end LowDimensionalTopology.Geometry.Surfaces
