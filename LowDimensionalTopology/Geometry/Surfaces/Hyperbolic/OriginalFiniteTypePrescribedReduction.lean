/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedHubbardPrescribedDecomposition
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompactAutomaticPants

/-! From finite prescribed cuts to the forward direction of the original equivalence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

open LowDimensionalTopology.Unproved.Teichmuller

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
variable (G : OriginalCompleteGeodesicBoundaryMetric U A)

/-- In a finite completed decomposition there are no residual geodesics. -/
theorem OriginalFiniteCompletedPants.no_residual [T2Space S]
    (D : OriginalFiniteCompletedPants G) : hubbardResidualComponents D.curves = ∅ :=
  hubbardResidualComponents_eq_empty_of_finite D.curves D.finite_curves

/-- Taking the empty initial family retains finite maximality and the full
intrinsic completed-pants conclusion, even on a surface with boundary. -/
theorem exists_finite_type_pants_of_prescribed (h : OriginalFiniteTypePrescribedPants)
    (hχ : OriginalNegativeEulerBetti S) (hf : OriginalHasNoFunnelEnds G)
    (hS : HasFiniteRetainedConformalPresentation U A) :
    ∃ D : OriginalFiniteCompletedPants G,
      Maximal (IsOriginalInteriorGeodesicMulticurve G) D.curves := by
  have h₀ : IsOriginalInteriorGeodesicMulticurve G ∅ := by
    simp [IsOriginalInteriorGeodesicMulticurve, IsMulticurve]
  obtain ⟨D, _, hm⟩ := h S _ U A G hχ hf hS ∅ finite_empty h₀
  exact ⟨D, hm⟩

/-- The prescribed extension is used only on the finite-type side.
The converse still has to construct the original conformal presentation. -/
theorem finite_type_pants_equivalence_iff_reverse_of_prescribed
    (h : OriginalFiniteTypePrescribedPants) :
    OriginalFiniteTypePantsEquivalence ↔
      ∀ (X : Type) (tX : TopologicalSpace X),
        letI := tX
        ∀ (V : TopologicalSpace.Opens X) (B : RiemannAtlas V)
          (H : OriginalCompleteGeodesicBoundaryMetric V B),
          OriginalNegativeEulerBetti X → OriginalHasNoFunnelEnds H →
            HasOriginalFiniteCompletedPants H → HasFiniteRetainedConformalPresentation V B := by
  constructor
  · intro he X tX V B H hχ hf
    exact (he X tX V B H hχ hf).mpr
  · intro hr X tX V B H hχ hf
    refine ⟨fun hS => ?_, hr X tX V B H hχ hf⟩
    obtain ⟨D, _⟩ := exists_finite_type_pants_of_prescribed H h hχ hf hS
    exact ⟨D⟩

end LowDimensionalTopology.Geometry.Surfaces
