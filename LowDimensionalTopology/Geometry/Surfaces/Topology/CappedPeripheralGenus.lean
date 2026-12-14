/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PositiveGenusEssentialCircle
public import LowDimensionalTopology.Geometry.Surfaces.Topology.NestedDiscBoundaryHomotopy

/-! If all essential simple circles in a retained open region are freely
homotopic on the WHOLE extension to frontier circles, its actual capped
surface has genus zero. The continuous whole-extension map and its genuine
open-region square are explicit, so homotopies are transported on the same
space on which they were proved.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces

/-- An actual cap-complement presentation and a genuine continuous map
on the WHOLE extension detect zero capped genus from peripheral essential
simple classes. The homotopies are allowed on that whole extension. -/
theorem capped_genus_eq_zero_of_peripheral_simple_circles
    {N W : Type} [TopologicalSpace N] [TopologicalSpace W] [ConnectedSpace W]
    {g : ℕ} (hgenus : HasTopologicalGenus W g)
    (hW : GraphMinor.Surface.IsClosedSurface W) (n : ℕ) (A : Fin n → Set W)
    (hA : ∀ i, GraphMinor.Surface.IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (U : Set N) (E : U ≃ₜ ↥((⋃ i, A i)ᶜ)) (F : C(N, W))
    (hF : ∀ x : U, F x.val = (E x).val)
    (hfront : ∀ d : C(Circle, N), range d ⊆ frontier U →
      ∃ i, range (F.comp d) ⊆ A i)
    (hperipheral : ∀ c : EssentialSimpleCircle N, range c.val ⊆ U →
      ∃ d : C(Circle, N), c.val.Homotopic d ∧ range d ⊆ frontier U) : g = 0 := by
  by_contra hzero
  have hg : 0 < g := Nat.pos_of_ne_zero hzero
  obtain ⟨cW, hcW⟩ := hgenus.exists_essential_circle_avoiding_caps hg hW n A hA hdis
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
  obtain ⟨d, hcd, hd⟩ := hperipheral c hcU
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

end LowDimensionalTopology.Geometry.Surfaces
