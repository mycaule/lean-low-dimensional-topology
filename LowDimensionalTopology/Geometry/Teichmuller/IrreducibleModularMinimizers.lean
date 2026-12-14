/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalProvedGeodesicConsumers
public import LowDimensionalTopology.Geometry.Teichmuller.NativeMumfordSequentialCompactnessProof

/-! An irreducible class attains its infimal displacement on a native
marked surface. The two further classification criteria no longer
require separate compactness or geodesic cutting inputs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
open Surfaces LiZhongQC
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

local notation "AutR" =>
  @SourceQCModular.Aut X _ R.toRiemannAtlas.toChartedSpace R.toRiemannAtlas.isManifold

/-- Actual minimizing marked surface for an irreducible class. -/
theorem exists_native_minimizingPoint_of_irreducible_proved
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (a : AutR) (hirred : IsIrreducible a.val) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∃ p : TeichmullerSpace.{0, 0} R,
      IsMinimizingPoint R (SourceQCModular.mk a) (TeichmullerSpace.toSource R p) :=
  exists_native_minimizingPoint_of_irreducible_of_mumford_proved_geometry R hg hgenus
    (nativeMumfordSequentialCompactness_proved R hg hgenus) a hirred

/-- Every positive irreducible original homeomorphism has elliptic or hyperbolic class. -/
theorem elliptic_or_hyperbolic_of_irreducible_originalHomeomorph_proved
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (f : X ≃ₜ X)
    (hf : let := R.toRiemannAtlas.toChartedSpace
      let := R.toRiemannAtlas.isManifold
      IsOrientationPreservingRS f) (hirred : IsIrreducible f) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ q : SourceQCModular.Aut X,
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) (SourceQCModular.continuousMap q) →
        IsElliptic R (SourceQCModular.mk q) ∨ IsHyperbolic R (SourceQCModular.mk q) :=
  elliptic_or_hyperbolic_of_irreducible_originalHomeomorph_proved_geometry R hg hgenus
    (nativeMumfordSequentialCompactness_proved R hg hgenus) f hf hirred

/-- The remaining inputs are the reducible dichotomy and cyclic realization. -/
theorem exists_minimalComplexStructure_iff_periodic_or_irreducible_of_dynamics
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hD : OriginalReducibleModularDichotomy R g)
    (hNielsen : FiniteCyclicNielsenRealization R)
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
  exists_minimalComplexStructure_iff_periodic_or_irreducible_proved_geometry R hg hgenus
    hD hNielsen (nativeMumfordSequentialCompactness_proved R hg hgenus) f hf

/-- Exclusive classification assuming the two dynamical statements and cyclic realization. -/
theorem original_nonperiodic_pseudoAnosov_or_reducible_exclusive_of_dynamics
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hNielsen : FiniteCyclicNielsenRealization R)
    (hReducible : OriginalReducibleModularDichotomy R g)
    (hPA : OriginalPseudoAnosovModularCharacterization R g)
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
  original_nonperiodic_pseudoAnosov_or_reducible_exclusive_proved_geometry R hg hgenus
    (nativeMumfordSequentialCompactness_proved R hg hgenus) hNielsen hReducible hPA f hf hperiodic

end LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
