/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.PseudoAnosov
public import LowDimensionalTopology.Geometry.Teichmuller.NativeComplexMinimizers
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredSingularProductChart
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredSignedChanges
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredChartsHyperbolic
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHyperbolicPseudoAnosov

/-! Pseudo-Anosov representatives and hyperbolic displacement in the full QC quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

/-- The equivalence uses the measured foliations in the definition, including their
singular points, and preserves the prescribed homotopy class in both directions. -/
theorem originalPseudoAnosovModularCharacterization_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (g : ℕ) :
    1 < g → R.HasGenus g →
      letI := R.toRiemannAtlas.toChartedSpace
      letI := R.toRiemannAtlas.isManifold
      ∀ f : X ≃ₜ X, LiZhongQC.IsOrientationPreservingRS f →
        ∀ q : SourceQCModular.Aut X,
          ContinuousMap.Homotopic (ContinuousMap.ofClass f)
            (SourceQCModular.continuousMap q) →
          ((∃ h : X ≃ₜ X, IsPseudoAnosov R h ∧
            ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h)) ↔
              NativeMinimizers.IsHyperbolic R (SourceQCModular.mk q)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hg hgenus f _ γ hhom
  constructor
  · rintro ⟨h, ⟨hh, F, G, hF, hG, ht, l, hl, hf, hg'⟩, hhf⟩
    exact Measured.hyperbolic_of_measured_charts R hg hgenus hl
      (Measured.hasRawCharts hF hG ht) (Measured.measuredChanges hf hg')
      hf.2.1 hh γ (hhf.symm.trans hhom)
  · exact exists_pseudoAnosov_of_isHyperbolic R hg hgenus f γ hhom

end LowDimensionalTopology.Geometry.Teichmuller
