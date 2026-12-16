/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedFillingLengthTransport
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeMarkedSpectrumClosureAction
public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumCompactness

/-! Compactness of the entire projective marked length closure in its prescribed topology. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) (Nat.lt_of_succ_le hg) e m))

theorem isCompact_markedLengthSpectrumProjectiveClosure (a₀ : EssentialSimpleFreeClass X) :
    IsCompact (markedLengthSpectrumProjectiveClosure R hg hgenus a₀) := by
  obtain ⟨F, hF⟩ := exists_markedLengthSpectrum_finite_domination_of_geometric_bound
    R hg hgenus
  apply compact_projective_closure_of_testMass F id
    (nonzeroMarkedLengthSpectrum R hg hgenus a₀)
  intro a
  obtain ⟨C, _, h⟩ := hF a
  exact ⟨C, h⟩

theorem isCompact_frickeMarkedLengthSpectrumProjectiveClosure (a₀ : EssentialSimpleFreeClass X) :
    IsCompact (frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA a₀) := by
  rw [frickeMarkedLengthSpectrumProjectiveClosure_eq]
  exact isCompact_markedLengthSpectrumProjectiveClosure R hg hgenus a₀

end LowDimensionalTopology.Geometry.Teichmuller
