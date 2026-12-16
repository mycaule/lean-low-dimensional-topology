/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalRetainedRoundBoundary
public import LowDimensionalTopology.Geometry.Surfaces.AnalyticRetainedPresentation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteTypePrescribedReduction

/-! The original completed finite pants decomposition forces finite retained conformal type. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

open Fuchsian MeasureTheory
open LowDimensionalTopology.Geometry.Teichmuller

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A}

set_option backward.isDefEq.respectTransparency false in
/-- A finite intrinsic pants decomposition gives a finite presentation of
the original analytic surface, with its given boundary points retained.
Only the original negative Euler and no-funnel hypotheses are used. -/
theorem OriginalFiniteCompletedPants.hasFiniteRetainedConformalPresentation
    (P : OriginalFiniteCompletedPants G) (hnegative : OriginalNegativeEulerBetti S)
    (hno : OriginalHasNoFunnelEnds G) :
    HasFiniteRetainedConformalPresentation U A := by
  rcases Set.eq_empty_or_nonempty (U : Set S)ᶜ with hB | hB
  · exact P.hasFinitePresentation_of_empty_boundary hB hnegative hno
  · let input := G.withNonemptyBoundary hB
    obtain ⟨Y, tY, T, K, i, hi, ha, hk, hc, hreg, hsub, hf, hfront,
      n, e, hd, hb, he, han⟩ :=
      input.exists_compact_retained_region_of_completedPants P hnegative hno
    exact hasFinitePresentation_of_compact_round_region T K i hi ha hk hc hreg
      hsub hf hfront e hd hb he han

/-- The full reverse implication, with exactly the hypotheses of the
original equivalence and no assumption on the topology of the cut pieces
beyond the completed-pants definition itself. -/
theorem finite_retained_conformal_presentation_of_completedPants
    (hnegative : OriginalNegativeEulerBetti S) (hno : OriginalHasNoFunnelEnds G)
    (h : HasOriginalFiniteCompletedPants G) :
    HasFiniteRetainedConformalPresentation U A := by
  obtain ⟨P⟩ := h
  exact P.hasFiniteRetainedConformalPresentation hnegative hno

/-- Prescribed extension on the finite-type side alone now suffices
for the original two-way equivalence. -/
theorem originalFiniteTypePantsEquivalence_of_finite_prescribed :
      ∀ (S : Type) (tS : TopologicalSpace S),
        letI := tS
        ∀ (U : TopologicalSpace.Opens S) (A : RiemannAtlas U)
          (G : OriginalCompleteGeodesicBoundaryMetric U A),
          OriginalNegativeEulerBetti S → OriginalHasNoFunnelEnds G →
            (HasFiniteRetainedConformalPresentation U A ↔ HasOriginalFiniteCompletedPants G) :=
  (finite_type_pants_equivalence_iff_reverse_of_prescribed).mpr fun _ _ _ _ _ =>
    finite_retained_conformal_presentation_of_completedPants

end LowDimensionalTopology.Geometry.Surfaces
