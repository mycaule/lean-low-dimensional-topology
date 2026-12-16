module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticUpperHalfDistance
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.UniformizedUniqueness

/-!
# Explicit classical inputs for the actual smooth path carrier

The two independent inputs concern rectifiable arc factorization and smooth
approximation. Their proofs are given separately. The original
paths and the actual lifted differential are retained by their consumers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Geometry.Surfaces Geometry.Teichmuller LiZhongQC

/-- A path does not backtrack: equal values force constancy between their times. -/
def NativePathHasIntervalFibers {a b : UpperHalfPlane} (α : Path a b) : Prop :=
  ∀ s t : unitInterval, s ≤ t → α s = α t → ∀ u ∈ Icc s t, α u = α s

end LowDimensionalTopology.Geometry.Teichmuller
