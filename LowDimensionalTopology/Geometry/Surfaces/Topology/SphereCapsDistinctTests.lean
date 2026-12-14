/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.SphereCapsEssentialCircle

/-! Permute two caps on opposite sides of a separating circle.
The new circle bounds a disc after filling all but two marked cap points,
while the original circle still separates those two points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces


open GraphMinor.Surface

/-- The whole caps on each side allow a transposition. The two resulting
circles have different nullhomotopy tests in a common enlarged region. -/
theorem sphere_caps_distinguishable_circles
    {S : Type} [TopologicalSpace S] (hS : IsClosedSurface S) (hsphere : IsSphere S)
    {n : ℕ} (hn : 4 ≤ n) (A : Fin n → Set S)
    (hA : ∀ i, IsClosedDisc (A i)) (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (p : Fin n → S) (hp : ∀ i, p i ∈ A i)
    (Z : Set S) (hZ : (⋃ i, A i)ᶜ ⊆ Z) (hmiss : ∀ i, p i ∉ Z) :
    ∃ f g : C(Circle, Z), Function.Injective f ∧ Function.Injective g ∧
      (∀ a ∈ ({f, g} : Set C(Circle, Z)),
        range ((ContinuousMap.subtypeVal Z).comp a) ⊆ (⋃ i, A i)ᶜ ∧
        ∀ D : Set S, IsClosedDisc D → discBd D = range ((ContinuousMap.subtypeVal Z).comp a) →
          ∃ i j : Fin n, i ≠ j ∧ p i ∈ D ∧ p j ∈ D) ∧
      ∃ (U : Set S) (incl : C(Z, U)),
        ¬ (incl.comp f).Nullhomotopic ∧ (incl.comp g).Nullhomotopic := by
  classical
  let := hS.2.1
  let eS := Classical.choice hsphere
  let : ConnectedSpace S := eS.symm.surjective.connectedSpace eS.symm.continuous
  obtain ⟨c, hc, havoid, ⟨D, E, _, hD, hE, hbD, hbE, _, hmeet, _, huniq⟩, hsides⟩ :=
    sphere_caps_exists_separating_circle hS hsphere hn A hA hdis
  obtain ⟨i, j, hij, hi, hj⟩ := hsides D hD hbD
  obtain ⟨k, _, _, hk, _⟩ := hsides E hE hbE
  have hik : i ≠ k := by
    intro he
    have hh := hk (he ▸ hp i)
    exact (hi (hp i)).2 (hmeet ▸ ⟨(hi (hp i)).1, he.symm ▸ hh.1⟩)
  let ρ := Equiv.swap j k
  obtain ⟨e, he, _⟩ := exists_disc_family_match (κ := Fin 0) hS
    (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (by intro l; exact Fin.elim0 l)
    A (A ∘ ρ) hA (fun l => hA (ρ l)) hdis
    (fun _ _ h => hdis (ρ.injective.ne h)) (by intro l m; exact Fin.elim0 m)
    (by intro l m; exact Fin.elim0 m)
  have hm (l : Fin n) : e '' A l = A (ρ l) := he l
  have havoid' (x : Circle) : e (c x) ∈ (⋃ i, A i)ᶜ := by
    intro h
    obtain ⟨l, hl⟩ := mem_iUnion.mp h
    obtain ⟨b, rfl⟩ := ρ.surjective l
    rw [← hm] at hl
    exact havoid (mem_range_self x) (mem_iUnion.mpr ⟨b, e.injective.mem_set_image.mp hl⟩)
  let f : C(Circle, Z) := ⟨fun x => ⟨c x, hZ (havoid (mem_range_self x))⟩,
    c.continuous.subtype_mk _⟩
  let g : C(Circle, Z) := ⟨fun x => ⟨e (c x), hZ (havoid' x)⟩,
    (e.continuous.comp c.continuous).subtype_mk _⟩
  have hf : Function.Injective f := fun _ _ h => hc (congrArg Subtype.val h)
  have hg : Function.Injective g := fun _ _ h => hc (e.injective (congrArg Subtype.val h))
  have hgr : range ((ContinuousMap.subtypeVal Z).comp g) = e '' range c := (range_comp e c)
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · intro a ha
    rcases mem_insert_iff.mp ha with rfl | ha
    · refine ⟨havoid, ?_⟩
      intro L hL hbL
      obtain ⟨u, v, huv, hu, hv⟩ := hsides L hL hbL
      exact ⟨u, v, huv, (hu (hp u)).1, (hv (hp v)).1⟩
    rw [mem_singleton_iff.mp ha]
    refine ⟨by rintro _ ⟨x, rfl⟩; exact havoid' x, ?_⟩
    intro L hL hbL
    obtain ⟨hL', hb'⟩ := hL.image e.symm.continuous.continuousOn e.continuous.continuousOn
      (fun x _ => e.apply_symm_apply x)
    rw [hbL, hgr, image_image] at hb'
    simp only [e.symm_apply_apply, image_id'] at hb'
    obtain ⟨u, v, huv, hu, hv⟩ := hsides _ hL' hb'
    have hmem (w : Fin n) (hw : A w ⊆ (e.symm '' L) \ range c) : p (ρ w) ∈ L := by
      obtain ⟨z, hz, hez⟩ := show p (ρ w) ∈ e '' A w from (hm w).symm ▸ hp (ρ w)
      obtain ⟨x, hx, hxz⟩ := (hw hz).1
      rwa [← hez, ← hxz, e.apply_symm_apply]
    exact ⟨ρ u, ρ v, ρ.injective.ne huv, hmem u hu, hmem v hv⟩
  · let U := Z ∪ e '' E
    let incl : C(Z, U) := ⟨fun z => ⟨z.val, Or.inl z.property⟩, continuous_subtype_val.subtype_mk _⟩
    have hmissing (l : Fin n) (hl : A l ⊆ D \ range c) : p (ρ l) ∉ U := by
      rintro (h | ⟨z, hz, hez⟩)
      · exact hmiss _ h
      have hz' : e z ∈ e '' A l := (hm l).symm ▸ hez.symm ▸ hp (ρ l)
      have h₀ := hl (e.injective.mem_set_image.mp hz')
      exact h₀.2 (hmeet ▸ ⟨h₀.1, hz⟩)
    refine ⟨U, incl, ?_, ?_⟩
    · refine simpleCircle_not_nullhomotopic_of_no_disc hS (incl.comp f)
        (fun _ _ h => hf (Subtype.ext (congrArg (fun z : U => z.val) h))) ?_
      intro L hL hbL hsub
      rcases huniq L hL hbL with rfl | rfl
      · have h := hmissing i hi
        rw [show ρ i = i from Equiv.swap_apply_of_ne_of_ne hij hik] at h
        exact h (hsub (hi (hp i)).1)
      · have h := hmissing j hj
        rw [show ρ j = k from Equiv.swap_apply_left _ _] at h
        exact h (hsub (hk (hp k)).1)
    · obtain ⟨himage, _⟩ := hE.image e.continuous.continuousOn e.symm.continuous.continuousOn
        (fun x _ => e.symm_apply_apply x)
      apply closedDisc_circle_nullhomotopic_in_set himage (subset_union_right : e '' E ⊆ U)
      exact fun x => mem_image_of_mem e (show c x ∈ D ∩ E from hmeet.symm ▸ mem_range_self x).2

end LowDimensionalTopology.Geometry.Surfaces
