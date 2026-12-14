module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredRawChartOperations
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredPositiveChartRestriction

/-! Choose measured raw charts whose actual local homology signs are positive. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F G : SingularMeasuredFoliation R}

def orientedRawCharts (F G : SingularMeasuredFoliation R) : Set (OpenPartialHomeomorph X ℂ) :=
  {e | ∃ Q : ℂ → ℂ, RawChart F G e Q ∧ PositiveChart R e}

theorem orientedRawCharts_cover (hc : HasRawCharts F G) (p : X) :
    ∃ e ∈ orientedRawCharts F G, p ∈ e.source := by
  obtain ⟨e, Q, hp, he⟩ := hc p
  obtain ⟨U, hU, hpU, _, hpos | hpos⟩ := exists_positive_chart_restriction R e p hp
  · exact ⟨e.restrOpen U hU, ⟨Q, he.restrOpen U hU, hpos⟩, hp, hpU⟩
  · exact ⟨(e.restrOpen U hU).transHomeomorph Complex.conjCLE.toHomeomorph,
      ⟨reflectFunction Q, (he.restrOpen U hU).conj, hpos⟩, hp, hpU⟩

def rawCoefficient (F G : SingularMeasuredFoliation R) (e : OpenPartialHomeomorph X ℂ) : ℂ → ℂ := by
  classical
  exact if he : e ∈ orientedRawCharts F G then Classical.choose he else 0

theorem rawCoefficient_spec {e : OpenPartialHomeomorph X ℂ} (he : e ∈ orientedRawCharts F G) :
    RawChart F G e (rawCoefficient F G e) ∧ PositiveChart R e := by
  unfold rawCoefficient
  rw [dite_eq_left he]
  exact Classical.choose_spec he

end LowDimensionalTopology.Geometry.Teichmuller.Measured
