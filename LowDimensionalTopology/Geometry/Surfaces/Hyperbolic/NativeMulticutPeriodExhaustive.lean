module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutCrossingPeriodData

/-! The literal ordered finite partition has no additional cut point in
its full closed period, including its two repeated endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

private theorem finite_partition_knot_or_gap
    (n : ℕ) (τ : Fin (n + 1) → ℝ) (t : ℝ)
    (hzero : τ 0 ≤ t) (hlast : t ≤ τ (Fin.last n)) :
    (∃ j, τ j = t) ∨ ∃ i : Fin n, t ∈ Ioo (τ i.castSucc) (τ i.succ) := by
  induction n with
  | zero =>
    left
    exact ⟨0, le_antisymm hzero hlast⟩
  | succ n ih =>
    by_cases hprev : t ≤ τ (Fin.last n).castSucc
    · rcases ih (fun i => τ i.castSucc) hzero hprev with ⟨j, hj⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨j.castSucc, hj⟩
      · exact Or.inr ⟨i.castSucc, hi⟩
    · by_cases he : τ (Fin.last (n + 1)) = t
      · exact Or.inl ⟨Fin.last (n + 1), he⟩
      · exact Or.inr ⟨Fin.last n, lt_of_not_ge hprev, lt_of_le_of_ne hlast (Ne.symm he)⟩

namespace NativeMulticutCrossingPeriodData

variable {ι : Type*} {X : Type} [TopologicalSpace X] {p : ℍ → X}
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    {Z : ι → Set X} {reference : ι → Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

theorem exhaustive (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    p (d.clock t) ∈ ⋃ j, Z j ↔ ∃ i, d.cuts i = t := by
  constructor
  · intro hcut
    rcases finite_partition_knot_or_gap n d.cuts t
      (by simpa only [d.cuts_zero] using ht.1)
      (by simpa only [d.cuts_last] using ht.2) with h | ⟨i, hi⟩
    · exact h
    · exact (d.gap i t hi hcut).elim
  · rintro ⟨i, rfl⟩
    apply mem_iUnion.mpr
    refine ⟨d.label i, ?_⟩
    rw [← d.trace i]
    exact mem_image_of_mem p (d.crossing i)

end NativeMulticutCrossingPeriodData
end LowDimensionalTopology.Geometry.Surfaces
