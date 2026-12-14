/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ClosedDecomposingSystemCardinalities
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSimpleGeodesicConsumers
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerMulticurveStraightening

/-!
# Original source consumers with all geodesic cutting inputs produced

The actual maximal-system cardinalities, full-period simple representatives,
simultaneous straightening and circle homotopy dichotomy now have genuine
proved producers. The short-list repetition and irreducible dilatation bound
therefore need none of those extra inputs. The native minimizing and
classification consumers retain only their independent Mumford, finite
cyclic Nielsen and dynamical inputs. Every old API remains available.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- Actual original short simple lists repeat, using the proved exact
maximal-system cardinalities rather than a supplied count hypothesis. -/
theorem exists_equal_geodesic_trace_of_short_simple_list_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (qs : Fin (3 * g - 3 + 1) → OriginalClosedGeodesic M)
    (hsimple : ∀ i, Function.Injective ((qs i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hshort : ∀ i, (qs i).length.toReal < shortClosedGeodesicCutoff) :
    ∃ i j, i < j ∧ range (qs i).curve = range (qs j).curve :=
  exists_equal_geodesic_trace_of_short_simple_list R hg hgenus M
    (closedDecomposingSystemCardinalities_proved R hg hgenus M) qs hsimple hshort

/-- The actual irreducible QC length bound has all original geodesic
representative, counting, circle and simultaneous-straightening inputs
produced by their proofs. -/
theorem shortCutoff_le_pow_mul_length_of_irreducible_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (f : X ≃ₜ X) {K : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsKQCRS f K)
    (hirred : IsIrreducible f) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    shortClosedGeodesicCutoff ≤ K ^ (3 * g - 3) * q.length.toReal :=
  shortCutoff_le_pow_mul_length_of_irreducible R hg hgenus M
    (simpleClosedGeodesicRepresentatives R g M)
    (closedDecomposingSystemCardinalities_proved R hg hgenus M)
    Auxiliary.Topology.circleHomeomorphHomotopyDichotomy
    (original_simultaneousAdmissibleCurveStraightening R g) f hf hirred q hq

/-- The complete original source lower bound for irreducible maximal
dilatation, with no independent cutting,
counting, representative or straightening proposition supplied. -/
theorem irreducible_maximalDilatation_rpow_lower_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (f : X ≃ₜ X)
    (hf : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsQCRS f)
    (hirred : IsIrreducible f) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    let := R.toRiemannAtlas.toChartedSpace
    (shortClosedGeodesicCutoff / q.length.toReal) ^ (1 / ((3 * g - 3 : ℕ) : ℝ)) ≤
      (LiZhongQC.maxDilatationRS f).toReal :=
  irreducible_maximalDilatation_rpow_lower_of_straightening R hg hgenus M
    (closedDecomposingSystemCardinalities_proved R hg hgenus M)
    (original_simultaneousAdmissibleCurveStraightening R g) f hf hirred q hq

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
open Surfaces LiZhongQC
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

local notation "AutR" =>
  @SourceQCModular.Aut X _ R.toRiemannAtlas.toChartedSpace R.toRiemannAtlas.isManifold

/-- An irreducible original modular class has a genuine minimizing point
under the independent native Mumford input; every geodesic cutting input
on every positive original complex structure is now produced. -/
theorem exists_native_minimizingPoint_of_irreducible_of_mumford_proved_geometry
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hMumford : NativeMumfordSequentialCompactness R hg hgenus)
    (a : AutR) (hirred : IsIrreducible a.val) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∃ p : TeichmullerSpace.{0, 0} R,
      IsMinimizingPoint R (SourceQCModular.mk a) (TeichmullerSpace.toSource R p) :=
  exists_native_minimizingPoint_of_irreducible_of_mumford R hg hgenus
    (fun J => simpleClosedGeodesicRepresentatives J.surface g
      (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (fun J => closedDecomposingSystemCardinalities_proved J.surface (Nat.succ_le_of_lt hg) hgenus
      (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    Auxiliary.Topology.circleHomeomorphHomotopyDichotomy
    (original_simultaneousAdmissibleCurveStraightening R g) hMumford a hirred

/-- The actual irreducible original homeomorphism has elliptic or
hyperbolic modular class, retaining only the independent
native Mumford compactness input. -/
theorem elliptic_or_hyperbolic_of_irreducible_originalHomeomorph_proved_geometry
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hMumford : NativeMumfordSequentialCompactness R hg hgenus)
    (f : X ≃ₜ X)
    (hf : let := R.toRiemannAtlas.toChartedSpace
      let := R.toRiemannAtlas.isManifold
      IsOrientationPreservingRS f) (hirred : IsIrreducible f) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ q : SourceQCModular.Aut X,
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) (SourceQCModular.continuousMap q) →
        IsElliptic R (SourceQCModular.mk q) ∨ IsHyperbolic R (SourceQCModular.mk q) :=
  elliptic_or_hyperbolic_of_irreducible_originalHomeomorph R hg hgenus
    (fun J => simpleClosedGeodesicRepresentatives J.surface g
      (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (fun J => closedDecomposingSystemCardinalities_proved J.surface (Nat.succ_le_of_lt hg) hgenus
      (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (original_simultaneousAdmissibleCurveStraightening R g) hMumford f hf hirred

/-- The actual original minimal-structure criterion now
retains only the independent reducible modular dichotomy, finite cyclic
Nielsen realization and native Mumford compactness inputs. -/
theorem exists_minimalComplexStructure_iff_periodic_or_irreducible_proved_geometry
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hD : OriginalReducibleModularDichotomy R g)
    (hNielsen : FiniteCyclicNielsenRealization R)
    (hMumford : NativeMumfordSequentialCompactness R hg hgenus)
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
  exists_minimalComplexStructure_iff_periodic_or_irreducible_of_straightening R hg hgenus hD hNielsen
    (fun J => simpleClosedGeodesicRepresentatives J.surface g
      (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (fun J => closedDecomposingSystemCardinalities_proved J.surface (Nat.succ_le_of_lt hg) hgenus
      (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (original_simultaneousAdmissibleCurveStraightening R g) hMumford f hf

/-- The exact exclusive nonperiodic original classification
retains its four independent compactness, realization and dynamical inputs;
all original geodesic cutting and counting inputs are produced. -/
theorem original_nonperiodic_pseudoAnosov_or_reducible_exclusive_proved_geometry
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hMumford : NativeMumfordSequentialCompactness R hg hgenus)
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
  original_nonperiodic_pseudoAnosov_or_reducible_exclusive_of_straightening R hg hgenus
    (fun J => simpleClosedGeodesicRepresentatives J.surface g
      (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (fun J => closedDecomposingSystemCardinalities_proved J.surface (Nat.succ_le_of_lt hg) hgenus
      (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (original_simultaneousAdmissibleCurveStraightening R g)
    hMumford hNielsen hReducible hPA f hf hperiodic

end LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
