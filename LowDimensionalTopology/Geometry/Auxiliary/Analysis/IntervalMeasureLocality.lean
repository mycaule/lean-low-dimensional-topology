module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CompatibleLocalMeasures
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CompactRealCoordinateMeasures

/-! Equality of finite interval restrictions can be checked on arbitrarily small closed intervals. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal Topology

namespace LowDimensionalTopology.Geometry.Auxiliary

theorem measure_restrict_Icc_eq_of_subintervals (μ ν : Measure unitInterval)
    (a b : unitInterval) (hfinite : μ (Icc a b) < ∞)
    (heq : ∀ u v : unitInterval, u ≤ v → Icc u v ⊆ Icc a b → μ (Icc u v) = ν (Icc u v)) :
    μ.restrict (Icc a b) = ν.restrict (Icc a b) := by
  apply Measure.ext_of_Icc'
  · intro u v _
    apply ne_of_lt
    calc
      (μ.restrict (Icc a b)) (Icc u v) ≤ (μ.restrict (Icc a b)) univ := measure_mono (subset_univ _)
      _ = μ (Icc a b) := Measure.restrict_apply_univ _
      _ < ∞ := hfinite
  · intro u v _
    rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc]
    by_cases huv : max u a ≤ min v b
    · exact heq _ _ huv fun x hx =>
        ⟨(le_max_right u a).trans hx.1, hx.2.trans (min_le_right v b)⟩
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge huv), measure_empty, measure_empty]

/-- Closed interval neighborhoods suffice to compare arbitrary restrictions. -/
theorem measure_restrict_eq_of_local_subintervals (μ ν : Measure unitInterval) (S : Set unitInterval)
    (hloc : ∀ t ∈ S, ∃ a b : unitInterval,
      Icc a b ∈ 𝓝 t ∧ Icc a b ⊆ S ∧ μ (Icc a b) < ∞ ∧
        ∀ u v : unitInterval, u ≤ v → Icc u v ⊆ Icc a b → μ (Icc u v) = ν (Icc u v)) :
    μ.restrict S = ν.restrict S := by
  apply measure_restrict_eq_of_local
  intro t ht
  obtain ⟨a, b, hN, hsub, hfinite, heq⟩ := hloc t ht
  have hclosed := measure_restrict_Icc_eq_of_subintervals μ ν a b hfinite heq
  refine ⟨interior (Icc a b), isOpen_interior, mem_interior_iff_mem_nhds.mpr hN,
    interior_subset.trans hsub, ?_⟩
  exact Measure.restrict_congr_mono interior_subset hclosed

theorem measure_eq_of_local_subintervals (μ ν : Measure unitInterval)
    (hloc : ∀ t : unitInterval, ∃ a b : unitInterval,
      Icc a b ∈ 𝓝 t ∧ μ (Icc a b) < ∞ ∧
        ∀ u v : unitInterval, u ≤ v → Icc u v ⊆ Icc a b → μ (Icc u v) = ν (Icc u v)) : μ = ν := by
  have heq := measure_restrict_eq_of_local_subintervals μ ν univ fun t _ => by
    obtain ⟨a, b, hN, hfinite, heq⟩ := hloc t
    exact ⟨a, b, hN, subset_univ _, hfinite, heq⟩
  simpa only [Measure.restrict_univ] using heq

end LowDimensionalTopology.Geometry.Auxiliary
