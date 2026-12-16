/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliNormalReduction
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteLinearAnalyticRealization
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermNoetherian
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermIntegrallyClosed
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliNormalAnalyticDefinition

/-! Normal analytic structure and exact complex dimension on the original moduli quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open QuotientGerm Surfaces

/-- The full moduli quotient has normal analytic charts at all points.
The local rings have dimension three times the genus minus three, also
where the marking has nontrivial stabilizer. -/
theorem originalModuliNormalAnalyticSpace_proved :
    ∀ {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
      {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
      {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
      (hΓ : LiZhongQC.IsFuchsian Γ) {p : UpperHalfPlane → X}
      (hp : letI := R.toRiemannAtlas.toChartedSpace;
        LiZhongQC.IsUniformization Γ p),
      Geometry.Teichmuller.HasOriginalModuliNormalAnalyticPresentation R hg hgenus hΓ hp := by
  intro X _ R g hg hgenus Γ hΓ p hp
  exact originalModuli_normal_of_ordinary_analytic_theorems R hg hgenus hΓ hp
    (finiteLinearAnalyticRealization _) analyticGerms_noetherian
    analyticGerms_isIntegrallyClosed

end LowDimensionalTopology.Geometry.Teichmuller
