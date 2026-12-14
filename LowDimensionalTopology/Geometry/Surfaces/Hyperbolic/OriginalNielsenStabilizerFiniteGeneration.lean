module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerHomotopyType
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ModelFundamentalGroup
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteAreaModelGroup
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Double.BoundaryDoubleFundamentalGroup
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleArea

/-!
# Finite generation travels through the literal double fold

The fold induces a genuine surjection onto the original fundamental group.
The original inclusion induces the already-constructed fundamental-group
equivalence with the same stabilizer surface. Thus finite generation of the
actual double group passes to the exact stabilizer, without invoking the
false assertion that an arbitrary subgroup of a finitely generated group
is finitely generated.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalBorderedHyperbolicInput U A)

theorem OriginalBorderedHyperbolicInput.stabilizerGroup_fg_of_doubleGroup_fg
    (hfg : input.doubleHyperbolicModel.group.FG) : input.stabilizerModel.group.FG := by
  let s := input.boundary_nonempty.choose
  let d := boundaryDoublePositiveSheet (U : Set S)ᶜ s
  let := (input.doubleHyperbolicModel.fundamentalGroup_fg_iff d).mpr hfg
  let : Group.FG (FundamentalGroup S s) := Group.fg_of_surjective
    (f := FundamentalGroup.map (boundaryDoubleFold (U : Set S)ᶜ) d)
    (boundaryDoubleFold_fundamentalGroup_surjective (U : Set S)ᶜ s)
  let E := input.stabilizerFundamentalGroupEquiv s
  let := Group.fg_of_surjective (f := E.toMonoidHom) E.surjective
  exact (input.stabilizerModel.fundamentalGroup_fg_iff (input.stabilizerInclusion s)).mp inferInstance

/-- The actual double's finite area suffices for finite generation of the
same original extension group; no finite-generating-set certificate is assumed. -/
theorem OriginalBorderedHyperbolicInput.stabilizerGroup_fg_of_doubleArea_lt_top
    (harea : letI : MeasurableSpace (BoundaryDouble S (U : Set S)ᶜ) := borel _
      letI : BorelSpace (BoundaryDouble S (U : Set S)ᶜ) := ⟨rfl⟩
      input.doubleHyperbolicModel.areaMeasure univ < ⊤) : input.stabilizerModel.group.FG := by
  let : MeasurableSpace (BoundaryDouble S (U : Set S)ᶜ) := borel _
  let : BorelSpace (BoundaryDouble S (U : Set S)ᶜ) := ⟨rfl⟩
  exact input.stabilizerGroup_fg_of_doubleGroup_fg
    (input.doubleHyperbolicModel.group_fg_of_area_lt_top harea)

/-- The same original input itself supplies finite generation of its exact
stabilizer group. The double's finite area was derived from the two supplied
original sheet areas, and the actual fold supplies the required group image. -/
theorem OriginalBorderedHyperbolicInput.stabilizerGroup_finitely_generated :
    input.stabilizerModel.group.FG :=
  input.stabilizerGroup_fg_of_doubleArea_lt_top input.doubleModel_area_finite

end LowDimensionalTopology.Geometry.Surfaces
