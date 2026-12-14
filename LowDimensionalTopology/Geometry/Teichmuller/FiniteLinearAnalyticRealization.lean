/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantAnalyticExtension
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantOrbitRelations
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliChartReduction

/-! Finite analytic quotient charts with invariant holomorphic structure sheaf. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller


open FiniteInvariant

/-- Polynomial generators of the invariant algebra give analytic charts
realizing the quotient and its local holomorphic functions. -/
theorem finiteLinearAnalyticRealization (d : ℕ) : FiniteLinearAnalyticRealization d := by
  classical
  intro V K hV _ hK hinv
  let : Fintype K := hK.fintype
  obtain ⟨m, gen, hgen, r, W, F, hW, hF, ha, q, hq, hval, horb⟩ :=
    exists_finiteInvariant_zeroLocus_chart K V hV hinv
  refine ⟨m, r, W, F, coordinates K gen, hW, hF, ha, ⟨q, hq, hval, horb⟩, ?_⟩
  intro T hT hTV hi f hf he x hx
  have hw : coordinates K gen x ∈ W := by
    rw [← hval ⟨x, hTV hx⟩]
    exact (q ⟨x, hTV hx⟩).property.1
  exact invariant_extension K gen hgen T hT hi f hf he x hx
    (exists_orbit_polynomial_relation K gen hgen x) W hW hw

end LowDimensionalTopology.Geometry.Teichmuller
