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

theorem markedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure_proved
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus) :
    Disjoint
      (Set.range (fun t : TeichmullerSpace.{0, 0} R =>
        positiveSpectrumToNonnegative (markedLengthSpectrum R hg hgenus t)))
      (nonzeroWeightedIntersectionSpectrumClosure R hg hgenus hGeom) :=
  markedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure R hg hgenus hGeom
    (weightedIntersectionClosureSmallValues_proved R hg hgenus hGeom)

theorem frickeMarkedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure_proved
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R
      (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus) :
    Disjoint
      (Set.range (fun t : nativeFrickeImage hA =>
        positiveSpectrumToNonnegative
          (frickeMarkedLengthSpectrum R hg hgenus hA hAlt t)))
      (nonzeroWeightedIntersectionSpectrumClosure R hg hgenus hGeom) :=
  frickeMarkedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure R hg hgenus hA hAlt hGeom
    (weightedIntersectionClosureSmallValues_proved R hg hgenus hGeom)

variable {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R
      (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

theorem frickeProjectiveMarkedLengthSpectrum_disjoint_originalThurstonBoundary
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)
    (a₀ : EssentialSimpleFreeClass X) :
    Disjoint (range (frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀))
      (originalThurstonBoundary R hg hgenus hGeom) := by
  rw [range_frickeProjectiveMarkedLengthSpectrum]
  apply disjoint_left.mpr
  rintro _ ⟨t, rfl⟩ hb
  let f := nonzeroMarkedLengthSpectrum R hg hgenus a₀ t
  have hf := (projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff
    R hg hgenus hGeom f).mp hb
  exact disjoint_left.mp (markedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure_proved
    R hg hgenus hGeom) (show f.val ∈ range _ from ⟨t, rfl⟩) ⟨hf, f.property⟩

/-- Separation with the closed-surface intersection theory supplied internally. -/
theorem originalMarkedSpectrumSeparation :
    Disjoint
      (range (fun t : TeichmullerSpace.{0, 0} R =>
        positiveSpectrumToNonnegative (markedLengthSpectrum R hg hgenus t)))
      (nonzeroWeightedIntersectionSpectrumClosure R hg hgenus
        (closedCurveIntersectionGeometry R hg hgenus)) :=
  markedLengthSpectrum_disjoint_nonzeroWeightedIntersectionClosure_proved R hg hgenus _

end LowDimensionalTopology.Geometry.Teichmuller
