module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNielsenCore
public import Mathlib.Topology.Connected.Basic

/-!
# Whole off-core components of an original geodesic region

The actual frontier lies in the same group's closed core. Thus an off-core
component meeting the region lies entirely in its interior. Its projected
area is consequently finite under the original region's area hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

open Fuchsian Hyperbolic

variable {Y : Type} [TopologicalSpace Y] {RY : RiemannSurface Y}
variable {M : HyperbolicSurfaceModel RY}

/-- A point of the original region outside the closed core brings its whole
off-core connected component into the actual original interior. -/
theorem OriginalGeodesicBoundaryRegion.offCoreComponent_subset_interior
    (D : OriginalGeodesicBoundaryRegion M) {x : extendedUnitDisc}
    (hx : x ∈ D.region)
    (hxC : x ∉ closure
      (fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary)) :
    connectedComponentIn
      (closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary))ᶜ x ⊆
        interior D.region := by
  let C : Set extendedUnitDisc := closure
    (fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary)
  have hclosed : IsClosed D.region := by
    rw [← D.regular_closed]
    exact isClosed_closure
  have hcover : connectedComponentIn Cᶜ x ⊆ interior D.region ∪ D.regionᶜ := by
    intro y hy
    have hyC : y ∉ C := connectedComponentIn_subset Cᶜ x hy
    by_cases hyD : y ∈ D.region
    · exact Or.inl ((mem_interior_iff_notMem_frontier hyD).mpr
        (fun hyF => hyC (D.frontier_subset_closedNielsenCore hyF)))
    · exact Or.inr hyD
  rcases IsPreconnected.subset_or_subset isOpen_interior hclosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcover
      isPreconnected_connectedComponentIn with h | h
  · exact h
  · exact False.elim (h (mem_connectedComponentIn hxC) hx)

/-- The actual projection of any off-core component retained by the given
region has finite original quotient area. This is the finite-area side of
the remaining exclusion argument. -/
theorem OriginalGeodesicBoundaryRegion.offCoreComponent_area_lt_top
    (D : OriginalGeodesicBoundaryRegion M) {x : extendedUnitDisc}
    (hx : x ∈ D.region)
    (hxC : x ∉ closure
      (fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary)) :
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    M.areaMeasure (M.discCover '' connectedComponentIn
      (closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary))ᶜ x) < ⊤ := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  exact (measure_mono (image_mono
    ((D.offCoreComponent_subset_interior hx hxC).trans interior_subset))).trans_lt D.area_finite

end LowDimensionalTopology.Geometry.Surfaces
