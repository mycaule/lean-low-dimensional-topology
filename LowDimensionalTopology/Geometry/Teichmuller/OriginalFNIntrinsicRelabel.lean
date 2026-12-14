/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic

/-! Relabel the three actual intrinsic cuffs while retaining the entire
original extension, its model, kernel and projection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}

/-- A genuine permutation changes only the three actual cuff labels. -/
def OriginalFNIntrinsicPants.relabel
    (D : OriginalFNIntrinsicPants M C global) (σ : Equiv.Perm (Fin 3)) :
    OriginalFNIntrinsicPants M C (fun i => global (σ i)) where
  pants := D.pants
  seed := D.seed
  model := D.model
  cuff := fun i => D.cuff (σ i)
  compact_kernel := D.compact_kernel
  simple := fun i => D.simple (σ i)
  distinct := D.distinct.comp σ.injective
  frontier_census :=
    (σ.surjective.range_comp (fun i => range (D.cuff i).curve)).trans D.frontier_census
  projection := D.projection
  projection_eq := D.projection_eq
  cuffMap := fun i => D.cuffMap (σ i)
  cuffMap_val := fun i => D.cuffMap_val (σ i)

/-- Two distinct actual cuff indices can be the first two labels of a
genuine three-cuff permutation. -/
theorem exists_three_cuff_permutation (i j : Fin 3) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
  fin_cases i <;> fin_cases j
  all_goals try exact (hij rfl).elim
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by decide, by decide⟩
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2), by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩

end LowDimensionalTopology.Geometry.Teichmuller
