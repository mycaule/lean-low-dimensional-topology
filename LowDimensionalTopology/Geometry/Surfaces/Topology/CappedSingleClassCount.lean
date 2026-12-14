/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.SphereCapsDistinctTests
public import LowDimensionalTopology.Geometry.Surfaces.Topology.CappedSpherePeripheralCount
public import LowDimensionalTopology.Geometry.Surfaces.AtMostOneInteriorSimpleClass

/-! At most one interior class forces at most three spherical caps.
All homotopies are tested on the whole extension, retaining orientation
reversal in the equivalence relation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

open GraphMinor.Surface

/-- If the open core has at most one nonperipheral unoriented class,
its spherical completion has at most three caps. -/
theorem capped_sphere_count_of_atMostOneInteriorSimpleClass
    {N W : Type} [TopologicalSpace N] [TopologicalSpace W]
    (hW : IsClosedSurface W) (hsphere : IsSphere W)
    (n : ℕ) (A : Fin n → Set W)
    (hA : ∀ i, IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (p : Fin n → W) (hp : ∀ i, p i ∈ A i)
    (U : Set N) (E : U ≃ₜ ↥((⋃ i, A i)ᶜ)) (F : C(N, W))
    (hFemb : IsEmbedding F) (hmiss : ∀ i, p i ∉ range F)
    (hF : ∀ x : U, F x.val = (E x).val)
    (hfront : ∀ d : C(Circle, N), range d ⊆ frontier U →
      ∃ i, range (F.comp d) ⊆ A i)
    (hone : AtMostOneInteriorSimpleClass U) : n ≤ 3 := by
  by_contra hcount
  have hn : 4 ≤ n := by omega
  let := hW.2.1
  let eW := Classical.choice hsphere
  let : ConnectedSpace W := eW.symm.surjective.connectedSpace eW.symm.continuous
  have hZ : (⋃ i, A i)ᶜ ⊆ range F := by
    intro x hx
    let u := E.symm ⟨x, hx⟩
    exact ⟨u.val, (hF u).trans (congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩))⟩
  obtain ⟨f, g, hf, hg, hsides, V, incl, hfn, hgn⟩ :=
    sphere_caps_distinguishable_circles hW hsphere hn A hA hdis p hp (range F) hZ hmiss
  let G : N ≃ₜ range F := hFemb.toHomeomorph
  have hget (a : C(Circle, range F)) (ha : Function.Injective a) (ha' : a ∈ ({f, g} : Set _)) :
      ∃ c : EssentialSimpleCircle N, range c.val ⊆ U ∧
        (ContinuousMap.ofClass G).comp c.val = a ∧
        ¬ (∃ d : C(Circle, N), c.val.Homotopic d ∧ range d ⊆ frontier U) := by
    obtain ⟨havoid, htwo⟩ := hsides a ha'
    have hnon : ¬ a.Nullhomotopic := by
      apply simpleCircle_not_nullhomotopic_of_no_disc hW a ha
      intro D hD hbD hDZ
      obtain ⟨i, _, _, hi, _⟩ := htwo D hD hbD
      exact hmiss i (hDZ hi)
    let cZ : EssentialSimpleCircle (range F) := ⟨a, ha, hnon⟩
    let c := cZ.mapHomeomorph G.symm
    have hGc : (ContinuousMap.ofClass G).comp c.val = cZ.val := by
      apply ContinuousMap.ext
      intro z
      exact G.apply_symm_apply (cZ.val z)
    have hcU : range c.val ⊆ U := by
      rintro _ ⟨z, rfl⟩
      have hval : F (c.val z) = (cZ.val z).val :=
        congrArg Subtype.val (congrArg (fun k : C(Circle, range F) => k z) hGc)
      have hcap : F (c.val z) ∈ (⋃ i, A i)ᶜ :=
        hval.symm ▸ havoid (mem_range_self z)
      let u := E.symm ⟨F (c.val z), hcap⟩
      have hu : F u.val = F (c.val z) :=
        (hF u).trans (congrArg Subtype.val (E.apply_symm_apply ⟨F (c.val z), hcap⟩))
      exact hFemb.injective hu ▸ u.property
    refine ⟨c, hcU, hGc, ?_⟩
    rintro ⟨d, hcd, hd⟩
    obtain ⟨i, hi⟩ := hfront d hd
    let dZ : C(Circle, range F) := (ContinuousMap.ofClass G).comp d
    have hdZ : ∀ z, (dZ z).val ∈ A i := fun z => hi (mem_range_self z)
    have hhom : cZ.val.Homotopic dZ := by
      have hh := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass G)).comp hcd
      rwa [hGc] at hh
    exact simpleCircle_not_homotopic_into_cap hW A hA hdis p hp hmiss a ha htwo i dZ hdZ hhom
  obtain ⟨c, hc, hec, hnc⟩ := hget f hf (by simp)
  obtain ⟨d, hd, hed, hnd⟩ := hget g hg (by simp)
  have hcd := ((hone c d hc hd).resolve_left hnc).resolve_left hnd
  obtain ⟨v, hv⟩ := hgn
  have hmap := ContinuousMap.Homotopic.refl (ContinuousMap.ofClass G)
  apply hfn
  refine ⟨v, ?_⟩
  rcases (c.freeClass_eq_iff d).mp hcd with h | h
  · have hh := hmap.comp h
    rw [hec, hed] at hh
    exact ((ContinuousMap.Homotopic.refl incl).comp hh).trans hv
  · have hh : ((ContinuousMap.ofClass G).comp c.val).Homotopic
        (((ContinuousMap.ofClass G).comp d.val).comp circleReversal) := hmap.comp h
    rw [hec, hed] at hh
    exact ((ContinuousMap.Homotopic.refl incl).comp hh).trans
      (hv.comp (ContinuousMap.Homotopic.refl circleReversal))

end LowDimensionalTopology.Geometry.Surfaces
