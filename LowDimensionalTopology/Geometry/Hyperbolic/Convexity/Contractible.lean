module

public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.ModelCoordinates
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Nonempty genuine hyperbolically convex sets are contractible, by the actual
Klein homeomorphism and Mathlib's contraction of Euclidean convex sets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Complex.UnitDisc

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- A genuine nonempty disk-convex set contracts in its original subspace topology. -/
theorem DiscHConvex.contractibleSpace {S : Set 𝔻} (hS : DiscHConvex S) (hne : S.Nonempty) :
    ContractibleSpace S := by
  let : ContractibleSpace (kleinCoordinate '' S) :=
    ((discHConvex_iff_klein_convex S).mp hS).contractibleSpace (hne.image kleinCoordinate)
  exact (isEmbedding_kleinCoordinate.homeomorphImage S).contractibleSpace

/-- A genuine nonempty half-plane-convex set contracts in its original subspace topology. -/
theorem HConvex.contractibleSpace {S : Set ℍ} (hS : HConvex S) (hne : S.Nonempty) :
    ContractibleSpace S := by
  let : ContractibleSpace (cayleyHomeomorph '' S) := by
    change ContractibleSpace (halfPlaneToDisc '' S)
    exact ((hConvex_iff_cayley_discHConvex S).mp hS).contractibleSpace (hne.image halfPlaneToDisc)
  exact (cayleyHomeomorph.isEmbedding.homeomorphImage S).contractibleSpace

/-- The contraction uses the actual disk segments, hence gives actual simple connectedness. -/
theorem DiscHConvex.isSimplyConnected {S : Set 𝔻} (hS : DiscHConvex S) (hne : S.Nonempty) :
    IsSimplyConnected S := by
  let := hS.contractibleSpace hne
  exact (inferInstance : SimplyConnectedSpace S)

/-- The contraction uses the actual half-plane segments, hence gives actual simple connectedness. -/
theorem HConvex.isSimplyConnected {S : Set ℍ} (hS : HConvex S) (hne : S.Nonempty) :
    IsSimplyConnected S := by
  let := hS.contractibleSpace hne
  exact (inferInstance : SimplyConnectedSpace S)

end LowDimensionalTopology.Geometry.Hyperbolic
