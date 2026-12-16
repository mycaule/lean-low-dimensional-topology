module

public import LowDimensionalTopology.Geometry.Teichmuller.DECoverDescent
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegments
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticPiecewiseSmoothPath
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.UniformizedUniqueness

/-!
# An explicit classical carrier for an actual horizontal leaf circle

The original continuous clock is unrestricted. The carrier supplies a new
admissible parameter on the same embedded trace, with finite genuine zero
cuts and actual horizontal open sides. This finite admissible parameterization
is a classical input. It contains no metric or geodesic condition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Geometry.Surfaces Geometry.Teichmuller LiZhongQC

/-- An embedded based circle follows actual horizontal natural-coordinate
leaves at every regular point, without a regularity condition on its clock. -/
def IsActualHorizontalLeafLoop (ψ : ℂ → ℂ)
    {a : UpperHalfPlane} (C : Path a a) : Prop :=
  InjOn C (Ico (0 : unitInterval) 1) ∧
    ∀ t : unitInterval, ψ (C t : ℂ) ≠ 0 →
      ∃ e : OpenPartialHomeomorph ℂ ℂ,
        e.source ⊆ upperHalf ∧ (C t : ℂ) ∈ e.source ∧
        AnalyticOnNhd ℂ (e : ℂ → ℂ) e.source ∧
        (∀ z ∈ e.source, deriv (e : ℂ → ℂ) z ^ 2 = ψ z) ∧
        ∀ᶠ s : unitInterval in 𝓝 t,
          (C s : ℂ) ∈ e.source ∧ (e (C s : ℂ)).im = (e (C t : ℂ)).im

end LowDimensionalTopology.Geometry.Teichmuller
