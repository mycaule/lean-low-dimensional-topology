module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Ordered finite crossings in one genuine simple period, with base off the cut. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A simple periodic clock with finitely many actual cut points admits
a base off the cut and an increasing enumeration of exactly all crossings
in the resulting full closed period. Its length is the true cut-point count. -/
theorem exists_ordered_periodic_crossings
    {X : Type*} (f : ℝ → X) (Z : Set X) (T : ℝ) (hT : 0 < T)
    (hperiod : Function.Periodic f T)
    (hinj : ∀ a : ℝ, InjOn f (Ico a (a + T)))
    (hfinite : (range f ∩ Z).Finite) :
    ∃ a : ℝ, f a ∉ Z ∧ ∃ τ : Fin (range f ∩ Z).ncard ↪o ℝ,
      (∀ i, 0 < τ i ∧ τ i < T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, f (t + a) ∈ Z ↔ ∃ i, τ i = t := by
  classical
  let I := range f ∩ Z
  let E₀ := Ico (0 : ℝ) T ∩ f ⁻¹' Z
  have hE₀ : E₀.Finite := by
    apply (Set.finite_image_iff ((hinj 0).mono
      (show E₀ ⊆ Ico 0 (0 + T) by simpa only [zero_add] using inter_subset_left))).mp
    exact hfinite.subset (by rintro x ⟨t, ht, rfl⟩; exact ⟨mem_range_self _, ht.2⟩)
  obtain ⟨a, ha, haE₀⟩ := ((Set.Ioo_infinite hT).sdiff hE₀).nonempty
  have haoff : f a ∉ Z := fun haz => haE₀ ⟨⟨ha.1.le, ha.2⟩, haz⟩
  let F : ℝ → X := fun t => f (t + a)
  have hFperiod : Function.Periodic F T := by
    intro t
    change f (t + T + a) = f (t + a)
    rw [show t + T + a = (t + a) + T by ring]
    exact hperiod _
  have hFoff : F 0 ∉ Z := by simpa only [F, zero_add] using haoff
  have hFinj : InjOn F (Ico (0 : ℝ) T) := by
    intro s hs t ht hst
    have he : s + a = t + a := hinj a
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ hst
    linarith
  let E := Ico (0 : ℝ) T ∩ F ⁻¹' Z
  have hEinj : InjOn F E := hFinj.mono inter_subset_left
  have himage : F '' E = I := by
    apply subset_antisymm
    · rintro x ⟨t, ht, rfl⟩
      exact ⟨⟨t + a, rfl⟩, ht.2⟩
    · rintro x ⟨⟨t, rfl⟩, htZ⟩
      obtain ⟨v, hv, htv⟩ := hperiod.exists_mem_Ico hT t a
      refine ⟨v - a, ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩, ?_⟩
      · change f (v - a + a) ∈ Z
        rw [sub_add_cancel, ← htv]
        exact htZ
      · simpa only [F, sub_add_cancel] using htv.symm
  have hE : E.Finite := (Set.finite_image_iff hEinj).mp (himage.symm ▸ hfinite)
  have hcard : hE.toFinset.card = I.ncard := by
    rw [← Set.ncard_eq_toFinset_card E hE, ← hEinj.ncard_image, himage]
  let τ := hE.toFinset.orderEmbOfFin hcard
  have hτ (i : Fin I.ncard) : τ i ∈ E := by
    exact hE.mem_toFinset.mp (hE.toFinset.orderEmbOfFin_mem hcard i)
  refine ⟨a, haoff, τ, ?_, ?_⟩
  · intro i
    have hi := hτ i
    have hne : τ i ≠ 0 := fun he => hFoff (he ▸ hi.2)
    exact ⟨lt_of_le_of_ne hi.1.1 hne.symm, hi.1.2⟩
  · intro t ht
    constructor
    · intro htZ
      have htne : t ≠ T := by
        intro he
        subst t
        apply hFoff
        have heF : F T = F 0 := by simpa only [zero_add] using hFperiod 0
        exact heF ▸ htZ
      have htE : t ∈ E := ⟨⟨ht.1, lt_of_le_of_ne ht.2 htne⟩, htZ⟩
      have htτ : t ∈ range τ := by
        rw [Finset.range_orderEmbOfFin]
        exact hE.mem_toFinset.mpr htE
      exact htτ
    · rintro ⟨i, rfl⟩
      exact (hτ i).2

end LowDimensionalTopology.Geometry.Surfaces
