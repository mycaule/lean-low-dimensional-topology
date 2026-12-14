/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.ThreeCapsCircleSide
public import LowDimensionalTopology.Geometry.Surfaces.Topology.NestedDiscBoundaryHomotopy

/-! An embedded circle in a sphere minus three genuine closed discs is either
nullhomotopic or homotopic, within that same complement, into any chosen open
neighbourhood of one of the three cap boundaries. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface

/-- The full parametrized simple-circle classification needed for a pair of
pants. Both alternatives refer to homotopies in the actual open complement. -/
theorem sphere_three_caps_simple_circle_null_or_near_cap
    {S : Type*} [TopologicalSpace S] [T2Space S]
    (hS : IsSphere S) (C : Fin 3 → Set S) (hC : ∀ i, IsClosedDisc (C i))
    (U : Fin 3 → Set S) (hU : ∀ i, IsOpen (U i))
    (hCU : ∀ i, discBd (C i) ⊆ U i)
    (f : C(Circle, ↥((⋃ i, C i)ᶜ))) (hf : Function.Injective f) :
    f.Nullhomotopic ∨
      ∃ (i : Fin 3) (g : C(Circle, ↥((⋃ i, C i)ᶜ))),
        f.Homotopic g ∧ ∀ z, (g z).val ∈ U i := by
  let Z : Set S := (⋃ i, C i)ᶜ
  let f₀ : C(Circle, S) := (ContinuousMap.subtypeVal Z).comp f
  let F : Set S := range f₀
  have hf₀ : Function.Injective f₀ := fun x y h => hf (Subtype.ext h)
  have hF : IsOArc F := ⟨(f₀.continuous.isClosedEmbedding hf₀).isEmbedding.toHomeomorph⟩
  have hCF (i : Fin 3) : Disjoint (C i) F := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨z, rfl⟩
    exact (f z).property (mem_iUnion.mpr ⟨i, hx⟩)
  obtain ⟨D, j, hD, hb, hsplit, hmiss⟩ := sphere_circle_three_caps_side hS hF C
    (fun i => (hC i).isPathConnected.isConnected.isPreconnected) hCF
  rcases hsplit j with hj | hj
  · have hCD : C j ⊆ D \ discBd D := by
      intro x hx
      exact ⟨hj hx, fun h => Set.disjoint_left.mp (hCF j) hx (hb ▸ h)⟩
    obtain ⟨g, H, hH, hg⟩ := closedDisc_boundary_homotopy_near_inner
      (hC j) hD hCD f₀ (by rw [hb]) (hU j) (hCU j)
    have hDZ : D \ C j ⊆ Z := by
      rintro x ⟨hxD, hxC⟩ hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · exact hxC (hij ▸ hi)
      · exact Set.disjoint_left.mp (hmiss i hij) hi hxD
    have hgZ (z : Circle) : g z ∈ Z := by
      rw [← H.map_one_left z]
      exact hDZ (hH (1, z))
    let gZ : C(Circle, Z) := ⟨fun z => ⟨g z, hgZ z⟩, g.continuous.subtype_mk _⟩
    have hFG : f.Homotopic gZ := by
      refine ⟨⟨⟨fun q => ⟨H q, hDZ (hH q)⟩, H.continuous.subtype_mk _⟩, ?_, ?_⟩⟩
      · intro z
        exact Subtype.ext (H.map_zero_left z)
      · intro z
        exact Subtype.ext (H.map_one_left z)
    exact Or.inr ⟨j, gZ, hFG, hg⟩
  · have hnone (i : Fin 3) : Disjoint (C i) D := by
      by_cases hij : i = j
      · exact hij.symm ▸ hj
      · exact hmiss i hij
    have hDZ : D ⊆ Z := by
      intro x hxD hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (hnone i) hi hxD
    apply Or.inl
    apply closedDisc_circle_nullhomotopic_in_set hD hDZ f
    intro z
    apply discBd_subset D
    rw [hb]
    exact mem_range_self z

end LowDimensionalTopology.Geometry.Surfaces
