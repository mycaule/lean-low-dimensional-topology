module

public import LowDimensionalTopology.Geometry.Teichmuller.IrreducibleNativeMinimizer
public import LowDimensionalTopology.Geometry.Teichmuller.MinimalComplexStructureNecessaryTypes
public import LowDimensionalTopology.Geometry.Teichmuller.PeriodicMinimalComplexStructure

/-!
# The periodic-or-irreducible criterion for a minimizing structure

The necessary topological alternative, the cyclic Nielsen branch, and the
irreducible minimum-displacement theorem combine on the same original
positive homeomorphism. Periodicity is represented by an actual positive
finite-order homeomorphism in its genuine homotopy class.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers

open Surfaces LiZhongQC

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- An original jointly minimizing complex structure exists exactly in the
periodic homotopy or irreducible cases, with the independent inputs explicit. -/
theorem exists_minimalComplexStructure_iff_periodic_or_irreducible
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (f : X ≃ₜ X)
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := R.toRiemannAtlas.isManifold
      IsOrientationPreservingRS f) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    (∃ σ : PositiveComplexStructure R, IsMinimalComplexStructure R f σ) ↔
      (∃ h : X ≃ₜ X, IsOrientationPreservingRS h ∧ IsOfFinOrder h ∧
        ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h)) ∨
      IsIrreducible f := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  constructor
  · exact periodic_or_irreducible_of_minimalComplexStructure_of_reducibleDichotomy
      R hg hgenus f hf
  · rintro (hperiodic | hirred)
    · exact exists_minimalComplexStructure_of_homotopic_positive_periodic_of_nielsen
        R hg hgenus f hf hperiodic
    · obtain ⟨a, ha, _hcomparison, hexists⟩ :=
        originalHomeomorph_minimizer_comparison R hg hgenus f hf
      exact hexists.mpr
        (elliptic_or_hyperbolic_of_irreducible_originalHomeomorph_of_mumford
          R hg hgenus f hf hirred a ha)

end LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
