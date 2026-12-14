/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.SphereCapsEssentialCircle

/-!
# At most three spherical caps when all whole-extension simple classes are peripheral

The actual open region is the complement of the genuine closed caps. Its
inclusion square with the whole extension's embedding retains the same
original points. If there were four caps, the actual separating circle
constructed by finite disc matching would pull back to an essential circle
in that open region. Any alleged whole-extension homotopy to a frontier
circle would contradict the marked-cap Jordan--Epstein theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface

/-- A spherical cap complement whose essential simple classes are all
peripheral on the same whole extension has at most three actual caps. -/
theorem capped_sphere_cap_count_le_three_of_peripheral_simple_circles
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
    (hperipheral : ∀ c : EssentialSimpleCircle N, range c.val ⊆ U →
      ∃ d : C(Circle, N), c.val.Homotopic d ∧ range d ⊆ frontier U) : n ≤ 3 := by
  by_contra hcount
  have hn : 4 ≤ n := by omega
  have hZ : (⋃ i, A i)ᶜ ⊆ range F := by
    intro x hx
    let u := E.symm ⟨x, hx⟩
    exact ⟨u.val, (hF u).trans (congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩))⟩
  obtain ⟨cZ, havoid, hnonperipheral⟩ :=
    sphere_caps_exists_essential_nonperipheral_circle hW hsphere hn A hA hdis p hp (range F) hZ hmiss
  let G : N ≃ₜ range F := hFemb.toHomeomorph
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
  obtain ⟨d, hcd, hd⟩ := hperipheral c hcU
  obtain ⟨i, hi⟩ := hfront d hd
  let dZ : C(Circle, range F) := (ContinuousMap.ofClass G).comp d
  have hdZ : ∀ z, (dZ z).val ∈ A i := fun z => hi (mem_range_self z)
  have hhom : cZ.val.Homotopic dZ := by
    have hh := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass G)).comp hcd
    rwa [hGc] at hh
  exact hnonperipheral i dZ hdZ hhom

end LowDimensionalTopology.Geometry.Surfaces
