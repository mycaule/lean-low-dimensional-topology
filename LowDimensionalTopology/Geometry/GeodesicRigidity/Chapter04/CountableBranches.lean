module

public import Mathlib.Data.Set.Countable

public section

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {α : Type*} {ι : Type*} [Countable ι]

theorem exists_not_countable_inter_of_subset_iUnion {s : Set α} {C : ι → Set α}
    (hs : ¬ s.Countable) (hcover : s ⊆ ⋃ i, C i) :
    ∃ i, ¬ (s ∩ C i).Countable := by
  apply Classical.not_forall.mp
  intro h
  have hc : (⋃ i, s ∩ C i).Countable := Set.countable_iUnion h
  rw [← Set.inter_iUnion, Set.inter_eq_left.mpr hcover] at hc
  exact hs hc

theorem exists_eq_of_finite_inter_of_ne {s T : Set α} {C : ι → Set α}
    (hs : ¬ (T ∩ s).Countable) (hcover : s ⊆ ⋃ i, C i)
    (hfinite : ∀ i, T ≠ C i → (T ∩ C i).Finite) : ∃ i, T = C i := by
  have hsub : T ∩ s ⊆ ⋃ i, C i := Set.inter_subset_right.trans hcover
  obtain ⟨i, hi⟩ := exists_not_countable_inter_of_subset_iUnion hs hsub
  refine ⟨i, ?_⟩
  by_contra hne
  exact hi ((hfinite i hne).countable.mono
    (Set.inter_subset_inter_left (C i) Set.inter_subset_left))

end LowDimensionalTopology.Geometry.GeodesicRigidity
