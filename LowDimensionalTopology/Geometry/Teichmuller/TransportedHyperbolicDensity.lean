module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicFirstJets
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Transported hyperbolic density -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The source's literal density, with both actual spatial Wirtinger slots. -/
def transportedHyperbolicDensity
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (t : ℂ) (z : ℍ) : ℝ :=
  jacobian (canonicalFamily R p q t) z / (canonicalFamily R p q t z).im ^ 2

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
