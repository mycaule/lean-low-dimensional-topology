module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenBoundaryMulticurve
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerArea
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerFiniteGeneration
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerNonElementary
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicBoundaryInfiniteArea

/-!
# A constructed original finite-area geodesic-boundary region

All fields of the original independent region contract are now produced from
the given original input: the same closed convex region, actual whole group,
finite nonempty essential geodesic boundary, exact native frontier preimage
and original finite area. Its boundary choice is from proved existence,
without assuming any final region or extension certificate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Teichmuller

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalBorderedHyperbolicInput U A)

/-- A chosen actual finite geodesic boundary of the same original input. Its
existence, essentiality, disjointness and exact range have all been proved. -/
def OriginalBorderedHyperbolicInput.stabilizerBoundary : Set (EssentialSimpleCircle input.stabilizerSurface) :=
  input.exists_stabilizerGeodesicBoundary.choose

/-- The complete independent geodesic-boundary-region contract is constructed
from the given input, without assuming that region or an extension. -/
def OriginalBorderedHyperbolicInput.stabilizerGeodesicRegion :
    OriginalGeodesicBoundaryRegion input.stabilizerModel where
  non_elementary := input.stabilizerGroup_nonElementary
  finitely_generated := input.stabilizerGroup_finitely_generated
  region := input.stabilizerRegion
  regular_closed := input.stabilizerRegion_regular_closed
  interior_nonempty := input.stabilizerRegion_interior_nonempty
  invariant := input.stabilizerRegion_invariant
  convex := input.stabilizerRegion_convex
  boundary := input.stabilizerBoundary
  boundary_finite := input.exists_stabilizerGeodesicBoundary.choose_spec.1
  boundary_nonempty := input.exists_stabilizerGeodesicBoundary.choose_spec.2.1
  boundary_geodesic := input.exists_stabilizerGeodesicBoundary.choose_spec.2.2.1
  frontier_eq := input.stabilizerRegion_frontier_preimage.trans
    (congrArg (Set.preimage input.stabilizerModel.discCover)
      input.exists_stabilizerGeodesicBoundary.choose_spec.2.2.2.symm)
  area_finite := input.stabilizerRegion_area_finite

/-- The actual constructed whole stabilizer surface has infinite area; this
is now an unconditional consumer of the proved finite geodesic region. -/
theorem OriginalBorderedHyperbolicInput.stabilizerModel_area_univ_eq_top :
    letI : MeasurableSpace input.stabilizerSurface := borel _
    letI : BorelSpace input.stabilizerSurface := ⟨rfl⟩
    input.stabilizerModel.areaMeasure univ = ⊤ :=
  input.stabilizerGeodesicRegion.areaMeasure_univ_eq_top

end LowDimensionalTopology.Geometry.Surfaces
