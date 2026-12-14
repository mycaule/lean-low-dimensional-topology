module

public import LowDimensionalTopology.Geometry.Teichmuller.ComplexCanonicalAtlasKnownGenus
public import LowDimensionalTopology.Geometry.Teichmuller.ComplexTopologicalProperties

/-!
# Topological properties of the original coefficient quotient

The given reference genus identifies the original quotient topology with
the QC metric topology and the topology of its actual open Bers image.
Path connectedness, separation, a countable basis and local compactness
follow from the existing metric and finite-dimensional coordinate results.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces

universe u

variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hPresentation : Unproved.HandleGroupPresentation g)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {p : UpperHalfPlane → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

include hg hgenus hPresentation hΓ hfree hp

/-- The original coefficient quotient of a reference surface of genus greater
than one is path connected. -/
theorem canonical_pathConnected_of_hasGenus :
    PathConnectedSpace (TeichmullerSpace.{u, u} R) := by
  change @PathConnectedSpace (TeichmullerSpace.{u, u} R) (beltramiTopology R)
  rw [beltramiTopology_eq_fromQC R hg hgenus hPresentation]
  exact pathConnected_fromQCMetric R hg hgenus hPresentation hΓ hfree hp

/-- The original coefficient quotient topology is Hausdorff. -/
theorem canonical_t2Space_of_hasGenus :
    T2Space (TeichmullerSpace.{u, u} R) :=
  (canonicalBersCoordinates_isOpenEmbedding_of_hasGenus R hg hgenus
    hPresentation hΓ hfree hp).isEmbedding.t2Space

/-- The original coefficient quotient topology has a countable basis. -/
theorem canonical_secondCountable_of_hasGenus :
    SecondCountableTopology (TeichmullerSpace.{u, u} R) :=
  (canonicalBersCoordinates_isOpenEmbedding_of_hasGenus R hg hgenus
    hPresentation hΓ hfree hp).isEmbedding.secondCountableTopology

/-- The original coefficient quotient topology is locally compact. -/
theorem canonical_locallyCompact_of_hasGenus :
    LocallyCompactSpace (TeichmullerSpace.{u, u} R) :=
  (canonicalBersCoordinates_isOpenEmbedding_of_hasGenus R hg hgenus
    hPresentation hΓ hfree hp).locallyCompactSpace

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
