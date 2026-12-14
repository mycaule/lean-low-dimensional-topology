/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalOrientedCanonicalModelsAvailable
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalLastPairAxisAlternationProof
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeDomain

/-! The original positive cut supplies the genuine normalized models and
axis alternation used by the original finite Fricke coordinates. The actual
coordinate map, full QC topology, and entire native image are unchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) {p : X}
variable (D : OriginalOrientedCanonicalCut R g (lt_trans Nat.zero_lt_one hg) p)

/-- The actual full finite coordinate map separates all original marked
classes for the supplied original positive cut, without model premises. -/
theorem finiteFrickeCoordinates_injective_of_originalOrientedCut :
    Function.Injective (finiteFrickeCoordinates
      (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D)) :=
  finiteFrickeCoordinates_injective
    (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D)
    (fun m => (chosenCanonicalModel
      (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D) m).canonicalLastPairAxisAlternation)

/-- The original full QC topology has the same finite Fricke open embedding,
with actual model availability produced from the original positive cut. -/
theorem finiteFrickeCoordinates_openEmbedding_of_originalOrientedCut
    (hgenus : R.HasGenus g) :
    let mT : MetricSpace (TeichmullerSpace.{0, 0} R) :=
      TeichmullerSpace.qcMetricSpace R hg hgenus
    let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
      mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    IsOpenEmbedding (finiteFrickeCoordinates
      (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D)) :=
  finiteFrickeCoordinates_qc_isOpenEmbedding R hg hgenus
    (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D)
    (fun m => (chosenCanonicalModel
      (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D) m).canonicalLastPairAxisAlternation)

/-- The entire original Fricke image is an open simply connected domain
homeomorphic to the complete original coordinate space. -/
theorem nativeFrickeImage_domain_of_originalOrientedCut
    (hgenus : R.HasGenus g) :
    let hA := canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D
    IsOpen (nativeFrickeImage hA) ∧ IsConnected (nativeFrickeImage hA) ∧
      IsSimplyConnected (nativeFrickeImage hA) ∧
      Nonempty (nativeFrickeImage hA ≃ₜ (Fin (6 * g - 6) → ℝ)) :=
  nativeFrickeImage_domain R hg hgenus
    (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D)
    (fun m => (chosenCanonicalModel
      (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D) m).canonicalLastPairAxisAlternation)

end LowDimensionalTopology.Geometry.Teichmuller
