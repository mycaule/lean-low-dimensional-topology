/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PositiveGenusDistinctCircles
public import LowDimensionalTopology.Geometry.Surfaces.Topology.CappedPeripheralGenus

/-! Filling the caps preserves any two distinct essential classes from
the closed surface. A core with at most one interior class has genus zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces


/-- Lift both avoiding curves to the same open core, and use the
whole-surface cap map to test the homotopies. -/
theorem capped_genus_zero_of_atMostOneInteriorSimpleClass
    {N W : Type} [TopologicalSpace N] [TopologicalSpace W] [ConnectedSpace W]
    {g : ℕ} (hgenus : HasTopologicalGenus W g)
    (hW : GraphMinor.Surface.IsClosedSurface W) (n : ℕ) (A : Fin n → Set W)
    (hA : ∀ i, GraphMinor.Surface.IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (U : Set N) (E : U ≃ₜ ↥((⋃ i, A i)ᶜ)) (F : C(N, W))
    (hF : ∀ x : U, F x.val = (E x).val)
    (hfront : ∀ d : C(Circle, N), range d ⊆ frontier U →
      ∃ i, range (F.comp d) ⊆ A i)
    (hone : AtMostOneInteriorSimpleClass U) : g = 0 := by
  by_contra hzero
  obtain ⟨a, b, hab, ha, hb⟩ := hgenus.exists_distinct_simple_pair_avoiding_caps
    (Nat.pos_of_ne_zero hzero) hW n A hA hdis
  have lift (cW : EssentialSimpleCircle W) (hcW : range cW.val ⊆ (⋃ i, A i)ᶜ) :
      ∃ c : EssentialSimpleCircle N, range c.val ⊆ U ∧ F.comp c.val = cW.val ∧
        ¬ (∃ d : C(Circle, N), c.val.Homotopic d ∧ range d ⊆ frontier U) := by
    let cCap : C(Circle, ↥((⋃ i, A i)ᶜ)) :=
      ⟨fun z => ⟨cW.val z, hcW (mem_range_self z)⟩, cW.val.continuous.subtype_mk _⟩
    let cU : C(Circle, U) := ⟨fun z => E.symm (cCap z), E.symm.continuous.comp cCap.continuous⟩
    let cN : C(Circle, N) := (ContinuousMap.subtypeVal U).comp cU
    have hFc : F.comp cN = cW.val := by
      ext z
      exact (hF (cU z)).trans (congrArg Subtype.val (E.apply_symm_apply (cCap z)))
    have hinj : Function.Injective cN := by
      intro x y hxy
      apply cW.property.1
      rw [← hFc]
      exact congrArg F hxy
    have hnon : ¬ cN.Nullhomotopic := by
      intro hn
      have hh := hn.comp_right F
      rw [hFc] at hh
      exact cW.property.2 hh
    let c : EssentialSimpleCircle N := ⟨cN, hinj, hnon⟩
    have hcU : range c.val ⊆ U := by
      rintro _ ⟨z, rfl⟩
      exact (cU z).property
    refine ⟨c, hcU, hFc, ?_⟩
    rintro ⟨d, hcd, hd⟩
    obtain ⟨i, hi⟩ := hfront d hd
    let fD : C(Circle, A i) := ⟨fun z => ⟨F (d z), hi (mem_range_self z)⟩,
      (F.continuous.comp d.continuous).subtype_mk _⟩
    let : ContractibleSpace (A i) := closedDisc_contractibleSpace (hA i)
    have hnull : (F.comp d).Nullhomotopic :=
      ((id_nullhomotopic (A i)).comp_left fD).comp_right (ContinuousMap.subtypeVal (A i))
    obtain ⟨x, hx⟩ := hnull
    have hnullc : (F.comp cN).Nullhomotopic :=
      ⟨x, ((ContinuousMap.Homotopic.refl F).comp hcd).trans hx⟩
    rw [hFc] at hnullc
    exact cW.property.2 hnullc
  obtain ⟨c, hc, hec, hnc⟩ := lift a ha
  obtain ⟨d, hd, hed, hnd⟩ := lift b hb
  have hcd := ((hone c d hc hd).resolve_left hnc).resolve_left hnd
  apply hab
  rw [EssentialSimpleCircle.freeClass_eq_iff] at hcd ⊢
  rw [← hec, ← hed]
  exact hcd.imp (fun h => (ContinuousMap.Homotopic.refl F).comp h)
    (fun h => (ContinuousMap.Homotopic.refl F).comp h)

end LowDimensionalTopology.Geometry.Surfaces
