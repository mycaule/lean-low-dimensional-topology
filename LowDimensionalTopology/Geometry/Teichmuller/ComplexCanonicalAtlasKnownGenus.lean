module

public import LowDimensionalTopology.Geometry.Teichmuller.ComplexCanonicalAtlas
public import LowDimensionalTopology.Geometry.Teichmuller.ComplexQuotientTopologyKnownGenus

/-!
# The original coefficient quotient atlas from its reference genus

The proved comparison of the actual coefficient and QC topologies identifies
the original quotient topology with the topology induced by its actual Bers
coordinates. Their open embedding supplies the same singleton complex atlas
and its analytic transition maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped ContDiff Manifold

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

/-- The original coefficient quotient topology is induced by the actual Bers
coordinates of its marked-surface classes. -/
theorem beltramiTopology_eq_bersTopology :
    beltramiTopology R = bersTopology R hg hgenus hPresentation hΓ hfree hp :=
  (beltramiTopology_eq_fromQC R hg hgenus hPresentation).trans
    (fromQCMetricSpace_topology_eq_bersTopology R hg hgenus hPresentation hΓ hfree hp)

/-- The actual Bers coordinates embed the original coefficient quotient as
their bounded open image. -/
theorem canonicalBersCoordinates_isOpenEmbedding_of_hasGenus : Topology.IsOpenEmbedding
    (bersCoordinates R hg hgenus hPresentation hΓ hfree hp) := by
  exact ⟨⟨⟨beltramiTopology_eq_bersTopology R hg hgenus hPresentation hΓ hfree hp⟩,
    bersCoordinates_injective R hg hgenus hPresentation hΓ hfree hp⟩,
    isOpen_range_bersCoordinates R hg hgenus hPresentation hΓ hfree hp⟩

/-- The original coefficient quotient carries the singleton atlas of its
actual Bers coordinate map. -/
@[instance_reducible]
def canonicalComplexChartedSpace_of_hasGenus :
    ChartedSpace (Fin (3 * g - 3) → ℂ) (TeichmullerSpace.{u, u} R) :=
  (canonicalBersCoordinates_isOpenEmbedding_of_hasGenus R hg hgenus
    hPresentation hΓ hfree hp).singletonChartedSpace

/-- The actual quotient atlas has analytic transition maps. -/
theorem canonicalComplex_isManifold_of_hasGenus :
    let : ChartedSpace (Fin (3 * g - 3) → ℂ) (TeichmullerSpace.{u, u} R) :=
      canonicalComplexChartedSpace_of_hasGenus R hg hgenus hPresentation hΓ hfree hp
    IsManifold 𝓘(ℂ, Fin (3 * g - 3) → ℂ) ω (TeichmullerSpace.{u, u} R) :=
  (canonicalBersCoordinates_isOpenEmbedding_of_hasGenus R hg hgenus
    hPresentation hΓ hfree hp).isManifold_singleton

/-- The genus construction preserves the original canonical atlas wherever
the earlier smoothing interface is supplied. -/
theorem canonicalComplexChartedSpace_of_hasGenus_eq
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{u}) :
    canonicalComplexChartedSpace_of_hasGenus R hg hgenus hPresentation hΓ hfree hp =
      canonicalComplexChartedSpace R hg hgenus hPresentation hΓ hfree hp hsmooth := by
  rfl

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
