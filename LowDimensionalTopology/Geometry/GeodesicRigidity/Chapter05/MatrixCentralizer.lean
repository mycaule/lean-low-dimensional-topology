/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LowDimensionalTopology.External.TauCeti.LinearAlgebra.Matrix.Commute
public import Mathlib.LinearAlgebra.Span.Defs

public section

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F : Type*} [Field F] {C D : Matrix (Fin 2) (Fin 2) F}

theorem commute_fin_two_iff_mem_span_one (hC : C ∉ Set.range (Matrix.scalar (Fin 2))) :
    Commute C D ↔ D ∈ Submodule.span F {1, C} := by
  rw [TauCeti.commute_fin_two_iff hC, Submodule.mem_span_pair]
  refine exists_congr fun a ↦ exists_congr fun b ↦ ?_
  rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  exact eq_comm

theorem span_one_eq_of_commute_fin_two (hC : C ∉ Set.range (Matrix.scalar (Fin 2)))
    (hD : D ∉ Set.range (Matrix.scalar (Fin 2))) (hCD : Commute C D) :
    Submodule.span F {1, C} = Submodule.span F {1, D} := by
  apply Submodule.span_eq_span
  · exact Set.pair_subset (Submodule.subset_span (Set.mem_insert _ _))
      ((commute_fin_two_iff_mem_span_one hD).mp hCD.symm)
  · exact Set.pair_subset (Submodule.subset_span (Set.mem_insert _ _))
      ((commute_fin_two_iff_mem_span_one hC).mp hCD)

end LowDimensionalTopology.Geometry.GeodesicRigidity
