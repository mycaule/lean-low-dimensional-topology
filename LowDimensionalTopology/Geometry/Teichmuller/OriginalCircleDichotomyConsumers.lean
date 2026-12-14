module

public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleCircleRangeClassUnconditional
public import LowDimensionalTopology.Geometry.Surfaces.AdmissibleCurveClassCriterion
public import LowDimensionalTopology.Geometry.Teichmuller.MinimalComplexStructureCriterion
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalNielsenThurstonClassification

/-!
# Original-surface conclusions using the proved circle dichotomy

The actual circle-homeomorphism homotopy theorem removes that independent
input from the existing original-surface results. All remaining geometric
premises, original carriers and marked-structure conventions are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X]

/-- Reducibility is equivalent to preserving an admissible set of original
unoriented free classes, under simultaneous curve straightening. -/
theorem isReducible_iff_preserves_admissibleFreeClasses
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hStraight : LowDimensionalTopology.Unproved.Surfaces.SimultaneousAdmissibleCurveStraightening R g)
    (f : X ≃ₜ X) :
    IsReducible f ↔ ∃ C : AdmissibleMulticurve X,
      essentialSimpleFreeClassEquiv f '' C.freeClasses = C.freeClasses :=
  isReducible_iff_preserves_admissibleFreeClasses_of_straightening
    R hg hgenus Auxiliary.Topology.circleHomeomorphHomotopyDichotomy hStraight f

/-- The original maximal dilatation has the simple-geodesic lower bound,
under the remaining simple-representative, cardinality and straightening inputs. -/
theorem irreducible_maximalDilatation_rpow_lower
    (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (hSimple : LowDimensionalTopology.Unproved.Surfaces.SimpleClosedGeodesicRepresentatives R g M)
    (hCard : LowDimensionalTopology.Unproved.Surfaces.ClosedDecomposingSystemCardinalities
      R hg hgenus M)
    (hStraight : LowDimensionalTopology.Unproved.Surfaces.SimultaneousAdmissibleCurveStraightening
      R g)
    (f : X ≃ₜ X)
    (hf : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsQCRS f)
    (hirred : IsIrreducible f) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    letI := R.toRiemannAtlas.toChartedSpace
    (shortClosedGeodesicCutoff / q.length.toReal) ^ (1 / ((3 * g - 3 : ℕ) : ℝ)) ≤
      (LiZhongQC.maxDilatationRS f).toReal :=
  maximalDilatation_rpow_lower_of_irreducible R hg hgenus M hSimple hCard
    Auxiliary.Topology.circleHomeomorphHomotopyDichotomy hStraight f hf hirred q hq

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers

open Surfaces LiZhongQC
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- Every QC representative of the original positive irreducible map has an
elliptic or hyperbolic modular class under the remaining geometric inputs. -/
theorem elliptic_or_hyperbolic_of_irreducible_originalHomeomorph
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hSimple : ∀ J : PositiveComplexStructure R,
      LowDimensionalTopology.Unproved.Surfaces.SimpleClosedGeodesicRepresentatives
        J.surface g (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (hCard : ∀ J : PositiveComplexStructure R,
      LowDimensionalTopology.Unproved.Surfaces.ClosedDecomposingSystemCardinalities
        J.surface (Nat.succ_le_of_lt hg) hgenus
        (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (hStraight : LowDimensionalTopology.Unproved.Surfaces.SimultaneousAdmissibleCurveStraightening
      R g)
    (hMumford : LowDimensionalTopology.Unproved.Teichmuller.NativeMumfordSequentialCompactness
      R hg hgenus)
    (f : X ≃ₜ X)
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := R.toRiemannAtlas.isManifold
      IsOrientationPreservingRS f) (hirred : IsIrreducible f) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ q : SourceQCModular.Aut X,
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) (SourceQCModular.continuousMap q) →
        IsElliptic R (SourceQCModular.mk q) ∨ IsHyperbolic R (SourceQCModular.mk q) :=
  elliptic_or_hyperbolic_of_irreducible_originalHomeomorph_of_mumford
    R hg hgenus hSimple hCard Auxiliary.Topology.circleHomeomorphHomotopyDichotomy
    hStraight hMumford f hf hirred

/-- An original minimizing complex structure exists precisely in the positive
periodic homotopy or irreducible cases, under the remaining geometric inputs. -/
theorem exists_minimalComplexStructure_iff_periodic_or_irreducible_of_straightening
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hD : LowDimensionalTopology.Unproved.Teichmuller.OriginalReducibleModularDichotomy R g)
    (hNielsen : LowDimensionalTopology.Unproved.Teichmuller.FiniteCyclicNielsenRealization R)
    (hSimple : ∀ J : PositiveComplexStructure R,
      LowDimensionalTopology.Unproved.Surfaces.SimpleClosedGeodesicRepresentatives
        J.surface g (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (hCard : ∀ J : PositiveComplexStructure R,
      LowDimensionalTopology.Unproved.Surfaces.ClosedDecomposingSystemCardinalities
        J.surface (Nat.succ_le_of_lt hg) hgenus
        (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (hStraight : LowDimensionalTopology.Unproved.Surfaces.SimultaneousAdmissibleCurveStraightening
      R g)
    (hMumford : LowDimensionalTopology.Unproved.Teichmuller.NativeMumfordSequentialCompactness
      R hg hgenus)
    (f : X ≃ₜ X)
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := R.toRiemannAtlas.isManifold
      IsOrientationPreservingRS f) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    (∃ J : PositiveComplexStructure R, IsMinimalComplexStructure R f J) ↔
      (∃ h : X ≃ₜ X, IsOrientationPreservingRS h ∧ IsOfFinOrder h ∧
        ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h)) ∨
      IsIrreducible f :=
  exists_minimalComplexStructure_iff_periodic_or_irreducible
    R hg hgenus hD hNielsen hSimple hCard Auxiliary.Topology.circleHomeomorphHomotopyDichotomy
    hStraight hMumford f hf

/-- The original nonperiodic positive map has the exclusive pseudo-Anosov or
reducible alternative, under the remaining geometric and modular inputs. -/
theorem original_nonperiodic_pseudoAnosov_or_reducible_exclusive_of_straightening
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hSimple : ∀ J : PositiveComplexStructure R,
      LowDimensionalTopology.Unproved.Surfaces.SimpleClosedGeodesicRepresentatives
        J.surface g (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (hCard : ∀ J : PositiveComplexStructure R,
      LowDimensionalTopology.Unproved.Surfaces.ClosedDecomposingSystemCardinalities
        J.surface (Nat.succ_le_of_lt hg) hgenus
        (J.marked.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus))
    (hStraight : LowDimensionalTopology.Unproved.Surfaces.SimultaneousAdmissibleCurveStraightening
      R g)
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
  original_nonperiodic_pseudoAnosov_or_reducible_exclusive
    R hg hgenus hSimple hCard Auxiliary.Topology.circleHomeomorphHomotopyDichotomy
    hStraight hMumford hNielsen hReducible hPA f hf hperiodic

end LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
