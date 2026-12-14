module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeOpenEmbedding
public import LowDimensionalTopology.Geometry.Teichmuller.ComplexQuotientTopologyKnownGenus
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalLastPairAxisAlternationProof

/-!
# The actual Fricke open embedding on the original coefficient quotient

The proved genus comparison identifies the original coefficient quotient
topology with the actual QC metric topology. The existing Fricke open
embedding therefore applies to that original topology. Its inducing
equation identifies the named Fricke topology with the original topology.
The prescribed canonical models remain supplied; their axis alternation
and the required genus-specific topology comparison are proved.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) {e : X ≃ₜ PolygonQuotient g}

/-- The same actual finite coordinates openly embed the original coefficient
quotient, using the supplied canonical models and their proved alternation. -/
theorem finiteFrickeCoordinates_canonical_isOpenEmbedding
    (hgenus : R.HasGenus g)
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e) :
    Topology.IsOpenEmbedding (finiteFrickeCoordinates hA) := by
  change @Topology.IsOpenEmbedding (TeichmullerSpace.{0, 0} R) _
    (TeichmullerSpace.beltramiTopology R) _ (finiteFrickeCoordinates hA)
  rw [TeichmullerSpace.beltramiTopology_eq_fromQC R hg hgenus
    (canonicalHandleGroupPresentation g)]
  exact finiteFrickeCoordinates_qc_isOpenEmbedding R hg hgenus hA
    (fun m => (chosenCanonicalModel hA m).canonicalLastPairAxisAlternation)

/-- The coordinate-induced Fricke topology equals the unchanged original
coefficient quotient topology. -/
theorem nativeFrickeTopology_eq_canonical
    (hgenus : R.HasGenus g)
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e) :
    nativeFrickeTopology hA = TeichmullerSpace.beltramiTopology R :=
  (finiteFrickeCoordinates_canonical_isOpenEmbedding R hg hgenus hA).isEmbedding.isInducing.eq_induced.symm

end LowDimensionalTopology.Geometry.Teichmuller
