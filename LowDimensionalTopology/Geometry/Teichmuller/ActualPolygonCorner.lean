module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticUpperHalfDistance
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic

/-!
# Finite geometry of actual local quadratic geodesics

The two inputs are separate: extraction of a genuine finite simple polygon
from a repeated nonconstant local-geodesic trace, and the local corner-angle
bound. The original path and its actual adjacent side traces remain explicit.
Neither input states a loop exclusion or an angle-sum identity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Real ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Geometry.Surfaces Geometry.Teichmuller LiZhongQC

/-- The two actual one-sided traces of the original path follow the adjacent
sides of the supplied polygon, with either traversal orientation. -/
def FollowsActualPolygonCorner {a b : UpperHalfPlane} (δ : Path a b)
    (l v : ℝ) (c : ℂ) (r : ℝ) {φ : ℂ → ℂ} {n : ℕ} [NeZero n]
    (P : PhiPolygon φ n) (j : Fin n) : Prop :=
  let f : ℝ → ℂ := fun u => (δ.extend u : ℂ)
  let A : ℂ → ℂ := fun w => c + (r : ℂ) * w
  ∃ s u t ε η : ℝ,
    0 ≤ s ∧ l ≤ s ∧ s < u ∧ u < t ∧ t ≤ v ∧ t ≤ 1 ∧
    0 < ε ∧ ε < 1 ∧ 0 < η ∧ η < 1 ∧ f u = A (P.vert j) ∧
    ((f '' Icc s u = A '' (P.side (j - 1) '' Icc (1 - ε) 1) ∧
      f '' Icc u t = A '' (P.side j '' Icc 0 η)) ∨
     (f '' Icc s u = A '' (P.side j '' Icc 0 η) ∧
      f '' Icc u t = A '' (P.side (j - 1) '' Icc (1 - ε) 1)))

end LowDimensionalTopology.Geometry.Teichmuller
