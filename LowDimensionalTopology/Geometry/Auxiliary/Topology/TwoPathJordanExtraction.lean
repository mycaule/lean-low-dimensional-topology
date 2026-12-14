/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.External.TauCeti.Topology.JordanCurve.Path
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.LocallyInjectiveIntervalLoop
public import Mathlib.Topology.Subpath

/-! Actual subinterval bigons of two embedded paths with common endpoints.
The two joining times are extremal visits to the other path's closed trace.
No finiteness or transversality of the set of intersections is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- A simple closed subarc cut from the original path, with no replacement
of either its trace or its parameter times. -/
def HasActualSimpleSubloop {Y : Type*} [TopologicalSpace Y] {a b : Y}
    (α : Path a b) : Prop :=
  ∃ s t : I, s < t ∧ α s = α t ∧ InjOn α (Ico s t)

/-- Two embedded original paths bound an excursion between two actual
joining times, with the whole first open subarc missing the second trace. -/
def HasActualTwoPathBigon {Y : Type*} [TopologicalSpace Y] {a b : Y}
    (α β : Path a b) : Prop :=
  Function.Injective α ∧ Function.Injective β ∧
    ∃ s t v w : I, s < t ∧ v ≠ w ∧ α s = β v ∧ α t = β w ∧
      ∀ x ∈ Ioo s t, α x ∉ range β

/-- Any excursion of one embedded path outside a second path's trace has
two original joining times, and its whole open subarc misses that trace. -/
theorem exists_actual_twoPath_excursion
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {a b : Y}
    (α β : Path a b) (hα : Function.Injective α)
    (u : I) (hu : α u ∉ range β) :
    ∃ s t v w : I, s < t ∧ v ≠ w ∧ α s = β v ∧ α t = β w ∧
      ∀ x ∈ Ioo s t, α x ∉ range β := by
  let K : Set I := α ⁻¹' range β
  have hK : IsClosed K := (isCompact_range β.continuous).isClosed.preimage α.continuous
  have h0 : (0 : I) ∈ K := by
    refine ⟨0, ?_⟩
    simp
  have h1 : (1 : I) ∈ K := by
    refine ⟨1, ?_⟩
    simp
  have hleft : (K ∩ Iic u).Nonempty := ⟨0, h0, u.property.1⟩
  have hright : (K ∩ Ici u).Nonempty := ⟨1, h1, u.property.2⟩
  obtain ⟨s, hs, hsmax⟩ := (hK.inter isClosed_Iic).isCompact.exists_isMaxOn
    hleft continuousOn_id
  obtain ⟨t, ht, htmin⟩ := (hK.inter isClosed_Ici).isCompact.exists_isMinOn
    hright continuousOn_id
  have hsu : s < u := lt_of_le_of_ne hs.2 (fun h => hu (h ▸ hs.1))
  have hut : u < t := lt_of_le_of_ne ht.2 (fun h => hu (h ▸ ht.1))
  obtain ⟨v, hv⟩ := hs.1
  obtain ⟨w, hw⟩ := ht.1
  have hvw : v ≠ w := by
    intro he
    exact (hsu.trans hut).ne (hα (hv.symm.trans (he ▸ hw)))
  refine ⟨s, t, v, w, hsu.trans hut, hvw, hv.symm, hw.symm, ?_⟩
  intro x hx hxK
  rcases le_total x u with hxu | hux
  · exact hx.1.not_ge (hsmax ⟨hxK, hxu⟩)
  · exact hx.2.not_ge (htmin ⟨hxK, hux⟩)

private theorem subpath_injective_of_ne
    {Y : Type*} [TopologicalSpace Y] {a b : Y} (γ : Path a b)
    (hγ : Function.Injective γ) {s t : I} (hst : s ≠ t) :
    Function.Injective (γ.subpath s t) := by
  intro u v huv
  have h := congrArg (fun x : I => (x : ℝ)) (hγ huv)
  simp only [Icc.coe_convexComb] at h
  have hp : ((t : ℝ) - s) * ((u : ℝ) - v) = 0 := by nlinarith only [h]
  have hst' : (t : ℝ) - s ≠ 0 := sub_ne_zero.mpr
    (fun h => hst (Subtype.ext h.symm))
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hst'))

/-- The two actual original subintervals of an excursion form a Jordan
curve. Its full boundary is retained, even if the second interval is reversed. -/
theorem actual_twoPath_excursion_isJordanCurve
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {a b : Y}
    (α β : Path a b) (hα : Function.Injective α) (hβ : Function.Injective β)
    (s t v w : I) (hst : s < t) (hvw : v ≠ w)
    (hs : α s = β v) (ht : α t = β w)
    (hmiss : ∀ x ∈ Ioo s t, α x ∉ range β) :
    TauCeti.IsJordanCurve (α '' Icc s t ∪ β '' uIcc v w) := by
  let A := α.subpath s t
  let B := (β.subpath v w).cast hs ht
  have hAi : Function.Injective A := subpath_injective_of_ne α hα hst.ne
  have hBi : Function.Injective B := subpath_injective_of_ne β hβ hvw
  have hArange : range A = α '' Icc s t := Path.range_subpath_of_le α s t hst.le
  have hBrange : range B = β '' uIcc v w := Path.range_subpath β v w
  have hinter : range A ∩ range B = {α s, α t} := by
    rw [hArange, hBrange]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, z, hz, he⟩
      by_cases hxs : x = s
      · exact Or.inl (congrArg α hxs)
      by_cases hxt : x = t
      · exact Or.inr (congrArg α hxt)
      have hx' : x ∈ Ioo s t :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxs), lt_of_le_of_ne hx.2 hxt⟩
      exact (hmiss x hx' ⟨z, he⟩).elim
    · rintro (rfl | rfl)
      · exact ⟨⟨s, left_mem_Icc.mpr hst.le, rfl⟩,
          ⟨v, left_mem_uIcc, hs.symm⟩⟩
      · exact ⟨⟨t, right_mem_Icc.mpr hst.le, rfl⟩,
          ⟨w, right_mem_uIcc, ht.symm⟩⟩
  rw [← hArange, ← hBrange]
  exact TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hAi hBi hinter

/-- Distinct locally embedded original paths with common endpoints have
either a simple subloop or an actual two-path bigon. Infinite intersection
sets and shared subarcs require no additional hypothesis. -/
theorem actual_twoPath_jordan_extraction
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {a b : Y}
    (α β : Path a b) (hα : IsLocallyInjective α) (hβ : IsLocallyInjective β)
    (hne : range α ≠ range β) :
    HasActualSimpleSubloop α ∨ HasActualSimpleSubloop β ∨
      HasActualTwoPathBigon α β ∨ HasActualTwoPathBigon β α := by
  by_cases hαi : Function.Injective α
  · by_cases hβi : Function.Injective β
    · by_cases hsub : range α ⊆ range β
      · have hnot : ¬ range β ⊆ range α := fun h => hne (Subset.antisymm hsub h)
        obtain ⟨x, hx, hout⟩ := Set.not_subset.mp hnot
        obtain ⟨u, rfl⟩ := hx
        exact Or.inr (Or.inr (Or.inr
          ⟨hβi, hαi, exists_actual_twoPath_excursion β α hβi u hout⟩))
      · obtain ⟨x, hx, hout⟩ := Set.not_subset.mp hsub
        obtain ⟨u, rfl⟩ := hx
        exact Or.inr (Or.inr (Or.inl
          ⟨hαi, hβi, exists_actual_twoPath_excursion α β hαi u hout⟩))
    · exact Or.inr (Or.inl
        (exists_simple_subinterval_loop_of_locallyInjective β.continuous hβ hβi))
  · exact Or.inl
      (exists_simple_subinterval_loop_of_locallyInjective α.continuous hα hαi)

end LowDimensionalTopology.Geometry.Auxiliary.Topology
