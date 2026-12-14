/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PositiveGenusEssentialCircle
public import LowDimensionalTopology.Geometry.Surfaces.AtMostOneInteriorSimpleClass

/-! Two distinct unoriented simple classes survive in any positive-genus
surface with finitely many discs removed. The standard hyperbolic curves
and the two torus curves use the interfaces from Google DeepMind
formal-papers retained in the library. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces


open Teichmuller GraphMinor.Surface

private theorem map_distinct_pair {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (c d : EssentialSimpleCircle X) (hne : c.freeClass ≠ d.freeClass)
    (x : X) (hc : x ∉ range c.val) (hd : x ∉ range d.val) :
    ∃ a b : EssentialSimpleCircle Y, a.freeClass ≠ b.freeClass ∧
      (range a.val ∪ range b.val)ᶜ.Nonempty := by
  refine ⟨c.mapHomeomorph e, d.mapHomeomorph e, (essentialSimpleFreeClassEquiv e).injective.ne hne,
    e x, ?_⟩
  rintro (⟨u, hu⟩ | ⟨u, hu⟩)
  · exact hc ⟨u, e.injective hu⟩
  · exact hd ⟨u, e.injective hu⟩

private theorem torus_distinct_pair :
    ∃ c d : EssentialSimpleCircle (Circle × Circle), c.freeClass ≠ d.freeClass ∧
      (range c.val ∪ range d.val)ᶜ.Nonempty := by
  obtain ⟨c, hc⟩ := exists_essentialSimpleCircle_of_essential_curve_set _
    TopologicalSpace.isEssentialSimpleClosedCurve_torusMeridianCurve
  obtain ⟨d, hd⟩ := exists_essentialSimpleCircle_of_essential_curve_set _
    TopologicalSpace.isEssentialSimpleClosedCurve_torusLongitudeCurve
  have hm (z : Circle) : (c.val z).2 = 1 :=
    TopologicalSpace.mem_torusMeridianCurve_iff.mp (hc ▸ mem_range_self z)
  have hl (z : Circle) : (d.val z).1 = 1 :=
    TopologicalSpace.mem_torusLongitudeCurve_iff.mp (hd ▸ mem_range_self z)
  let p : C(Circle × Circle, Circle × Circle) :=
    ⟨fun w => (w.1, 1), continuous_fst.prodMk continuous_const⟩
  have he : p.comp c.val = c.val := ContinuousMap.ext fun z => Prod.ext rfl (hm z).symm
  have hnot (f : C(Circle, Circle × Circle)) (h : ∀ z, (f z).1 = 1) :
      ¬ c.val.Homotopic f := by
    intro hh
    apply c.property.2
    have hhom := (ContinuousMap.Homotopic.refl p).comp hh
    have hf : p.comp f = ContinuousMap.const _ (1, 1) :=
      ContinuousMap.ext fun z => Prod.ext (h z) rfl
    rw [he, hf] at hhom
    exact ⟨_, hhom⟩
  refine ⟨c, d, ?_, (-1, -1), ?_⟩
  · intro h
    rcases (c.freeClass_eq_iff d).mp h with h | h
    · exact hnot d.val hl h
    · exact hnot _ (fun z => hl (circleReversal z)) h
  · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact Circle.neg_ne_self 1 ((congrArg Prod.snd hu).symm.trans (hm u))
    · exact Circle.neg_ne_self 1 ((congrArg Prod.fst hu).symm.trans (hl u))

/-- One homeomorphism transfers both curves and a common avoided point. -/
theorem HasTopologicalGenus.exists_distinct_simple_pair
    {X : Type} [TopologicalSpace X] {g : ℕ}
    (hgenus : HasTopologicalGenus X g) (hg : 0 < g) :
    ∃ c d : EssentialSimpleCircle X, c.freeClass ≠ d.freeClass ∧
      (range c.val ∪ range d.val)ᶜ.Nonempty := by
  by_cases hgone : g = 1
  · subst g
    obtain ⟨F₀⟩ := hasTopologicalGenus_one_iff.mp hgenus
    let E : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
    let F := F₀.trans (Homeomorph.prodCongr E E)
    obtain ⟨c, d, hne, x, hx⟩ := torus_distinct_pair
    exact map_distinct_pair F.symm c d hne x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
  have hg₂ : 2 ≤ g := by omega
  obtain ⟨F₀⟩ := hgenus
  let F : X ≃ₜ TauCeti.UpperHalfPlane.HyperbolicSurface hg₂ := by
    cases g with
    | zero => omega
    | succ g => exact F₀.trans (PaperLibBaer.originalPolygonHomeomorphHyperbolicSurface hg₂)
  let i : Fin (3 * g - 3) := ⟨0, by omega⟩
  let j : Fin (3 * g - 3) := ⟨1, by omega⟩
  let k : Fin (3 * g - 3) := ⟨2, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; change 0 = 1 at this; omega
  have hik : i ≠ k := by intro h; have := congrArg Fin.val h; change 0 = 2 at this; omega
  have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; change 1 = 2 at this; omega
  exact map_distinct_pair F.symm (paperLibStandardPantsCircle hg₂ i)
    (paperLibStandardPantsCircle hg₂ j) ((paperLibStandardPantsCircle_freeClass_injective hg₂).ne hij)
    ((paperLibStandardPantsCircle hg₂ k).val 1)
    (fun h => disjoint_left.mp (paperLibStandardPantsCircle_disjoint hg₂ i k hik) h (mem_range_self 1))
    (fun h => disjoint_left.mp (paperLibStandardPantsCircle_disjoint hg₂ j k hjk) h (mem_range_self 1))

/-- Avoid a finite family of discs simultaneously, so that filling every
cap recovers two different essential classes on the very same surface. -/
theorem HasTopologicalGenus.exists_distinct_simple_pair_avoiding_caps
    {X : Type} [TopologicalSpace X] [ConnectedSpace X] {g : ℕ}
    (hgenus : HasTopologicalGenus X g) (hg : 0 < g)
    (hX : IsClosedSurface X) (n : ℕ) (A : Fin n → Set X)
    (hA : ∀ i, IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ c d : EssentialSimpleCircle X, c.freeClass ≠ d.freeClass ∧
      range c.val ⊆ (⋃ i, A i)ᶜ ∧ range d.val ⊆ (⋃ i, A i)ᶜ := by
  let := hX.2.1
  obtain ⟨c, d, hne, hx⟩ := hgenus.exists_distinct_simple_pair hg
  have hclosed := (isCompact_range c.val.continuous).isClosed.union
    (isCompact_range d.val.continuous).isClosed
  obtain ⟨B, hB, hBsub, hBdis⟩ :=
    exists_disjoint_closed_discs_in_open hX _ hclosed.isOpen_compl hx n
  obtain ⟨e, he, _⟩ := exists_disc_family_match (κ := Fin 0) hX
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by intro i; exact Fin.elim0 i)
    A B hA hB hdis hBdis (by intro i k; exact Fin.elim0 k) (by intro i k; exact Fin.elim0 k)
  have havoid (a : EssentialSimpleCircle X) (ha : range a.val ⊆ range c.val ∪ range d.val) :
      range (a.mapHomeomorph e.symm).val ⊆ (⋃ i, A i)ᶜ := by
    rintro _ ⟨z, rfl⟩ hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hE : e (e.symm (a.val z)) ∈ B i := he i ▸ mem_image_of_mem e hi
    rw [e.apply_symm_apply] at hE
    exact hBsub i hE (ha (mem_range_self z))
  exact ⟨_, _, (essentialSimpleFreeClassEquiv e.symm).injective.ne hne,
    havoid c subset_union_left, havoid d subset_union_right⟩

end LowDimensionalTopology.Geometry.Surfaces
