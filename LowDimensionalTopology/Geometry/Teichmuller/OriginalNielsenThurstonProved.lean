/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteCyclicNielsenProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReducibleModularDichotomyProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPseudoAnosovModularProof
public import LowDimensionalTopology.Geometry.Teichmuller.IrreducibleModularMinimizers
public import LowDimensionalTopology.Geometry.Teichmuller.ConditionalEllipticFiniteOrder

/-! Nielsen–Thurston classification in the original homotopy class of a closed surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

local notation "ModularR" =>
  @SourceQCModular.ModularGroup X _ R.toRiemannAtlas.toChartedSpace R.toRiemannAtlas.isManifold

/-- Elliptic classes are exactly the elements of finite order. -/
theorem isElliptic_iff_isOfFinOrder_proved
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (γ : ModularR) :
    IsElliptic R γ ↔ IsOfFinOrder γ :=
  isElliptic_iff_isOfFinOrder_of_nielsen R (finiteCyclicNielsenRealization_proved R) hg hgenus γ

/-- Existence of an extremal complex structure in the original homotopy problem. -/
theorem exists_minimalComplexStructure_iff_periodic_or_irreducible_proved
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (f : X ≃ₜ X)
    (hf : let := R.toRiemannAtlas.toChartedSpace
      let := R.toRiemannAtlas.isManifold
      IsOrientationPreservingRS f) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    (∃ J : PositiveComplexStructure R, IsMinimalComplexStructure R f J) ↔
      (∃ h : X ≃ₜ X, IsOrientationPreservingRS h ∧ IsOfFinOrder h ∧
        ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h)) ∨
      IsIrreducible f :=
  exists_minimalComplexStructure_iff_periodic_or_irreducible_of_dynamics R hg hgenus
    (originalReducibleModularDichotomy_proved R g) (finiteCyclicNielsenRealization_proved R) f hf

/-- Exactly one of pseudo-Anosov type or reducibility holds in a nonperiodic class. -/
theorem original_nonperiodic_pseudoAnosov_or_reducible_exclusive_proved
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (f : X ≃ₜ X)
    (hf : let := R.toRiemannAtlas.toChartedSpace
      let := R.toRiemannAtlas.isManifold
      IsOrientationPreservingRS f)
    (hperiodic : ¬ ∃ h : X ≃ₜ X,
      (let := R.toRiemannAtlas.toChartedSpace; IsOrientationPreservingRS h) ∧
        IsOfFinOrder h ∧
          ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h)) :
    ((∃ h : X ≃ₜ X, IsPseudoAnosov R h ∧
        ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h)) ∨
      IsReducible f) ∧
      ¬ ((∃ h : X ≃ₜ X, IsPseudoAnosov R h ∧
        ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h)) ∧
          IsReducible f) :=
  original_nonperiodic_pseudoAnosov_or_reducible_exclusive_of_dynamics R hg hgenus
    (finiteCyclicNielsenRealization_proved R) (originalReducibleModularDichotomy_proved R g)
    (originalPseudoAnosovModularCharacterization_proved R g) f hf hperiodic

end LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
