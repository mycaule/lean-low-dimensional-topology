/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedIntersectionClosureDisjoint
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeMarkedSpectrumClosureAction
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.WeightedIntersectionClosureSmallValuesProof
public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumClosure
public import LowDimensionalTopology.Geometry.Surfaces.ClosedCurveIntersectionGeometry

/-! Separation of marked lengths and intersection limits before and after projectivization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)

theorem markedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure_proved :
    Disjoint
      (Set.range (fun t : TeichmullerSpace.{0, 0} R =>
        positiveSpectrumToNonnegative (markedLengthSpectrum R hg hgenus t)))
      (nonzeroWeightedIntersectionSpectrumClosure R hg hgenus) :=
  markedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure R hg hgenus

theorem frickeMarkedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure_proved
    {e : X ≃ₜ PolygonQuotient g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) (Nat.lt_of_succ_le hg) e m)) :
    Disjoint
      (Set.range (fun t : nativeFrickeImage hA =>
        positiveSpectrumToNonnegative
          (frickeMarkedLengthSpectrum R hg hgenus hA t)))
      (nonzeroWeightedIntersectionSpectrumClosure R hg hgenus) :=
  frickeMarkedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure R hg hgenus hA

variable {e : X ≃ₜ PolygonQuotient g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) (Nat.lt_of_succ_le hg) e m))

theorem frickeProjectiveMarkedLengthSpectrum_disjoint_originalThurstonBoundary
    (a₀ : EssentialSimpleFreeClass X) :
    Disjoint (range (frickeProjectiveMarkedLengthSpectrum R hg hgenus hA a₀))
      (originalThurstonBoundary R hg hgenus) := by
  rw [range_frickeProjectiveMarkedLengthSpectrum]
  apply disjoint_left.mpr
  rintro _ ⟨t, rfl⟩ hb
  let f := nonzeroMarkedLengthSpectrum R hg hgenus a₀ t
  have hf := (projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff
    R hg hgenus f).mp hb
  exact disjoint_left.mp (markedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure_proved
    R hg hgenus) (show f.val ∈ range _ from ⟨t, rfl⟩) ⟨hf, f.property⟩

/-- Separation with the closed-surface intersection theory supplied internally. -/
theorem originalMarkedSpectrumSeparation :
    Disjoint
      (range (fun t : TeichmullerSpace.{0, 0} R =>
        positiveSpectrumToNonnegative (markedLengthSpectrum R hg hgenus t)))
      (nonzeroWeightedIntersectionSpectrumClosure R hg hgenus
       ) :=
  markedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure_proved R hg hgenus

end LowDimensionalTopology.Geometry.Teichmuller
