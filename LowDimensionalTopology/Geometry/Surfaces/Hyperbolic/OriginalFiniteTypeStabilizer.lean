module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerHomotopyType
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ModelFundamentalGroup
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NegativeBettiNonElementary
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FinitePunctureFundamentalGroup

/-!
# The exact stabilizer group from original finite type and Betti negativity

The geometric construction retains the original surface, its metric, and its
actual inclusion into the whole stabilizer quotient. Finite generation and
non-elementarity travel through that inclusion's proved homotopy equivalence.
Finite area is not an input, and no assertion about arbitrary subgroups of
finitely generated groups is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- The finite retained conformal presentation generates the actual original
fundamental group, and its actual inclusion generates the exact stabilizer. -/
theorem OriginalGeodesicBoundaryInput.stabilizerGroup_fg_of_finite_presentation
    (hfinite : HasFiniteRetainedConformalPresentation U A) :
    input.stabilizerModel.group.FG := by
  let s := input.boundary_nonempty.choose
  let : Group.FG (FundamentalGroup S s) := hfinite.fundamentalGroup_fg s
  let E := input.stabilizerFundamentalGroupEquiv s
  let := Group.fg_of_surjective (f := E.toMonoidHom) E.surjective
  exact (input.stabilizerModel.fundamentalGroup_fg_iff (input.stabilizerInclusion s)).mp
    inferInstance

/-- Original cardinal Betti negativity excludes elementary behavior of the
same stabilizer group, including when the original ranks are infinite. -/
theorem OriginalGeodesicBoundaryInput.stabilizerGroup_nonElementary_of_negative_betti
    (hnegative : OriginalNegativeEulerBetti S) :
    DiscreteGroups.IsNonElementary input.stabilizerModel.group :=
  input.stabilizerModel.nonElementary_of_negative_betti
    (hnegative.homotopyEquiv input.stabilizerHomotopyEquiv)

end LowDimensionalTopology.Geometry.Surfaces
