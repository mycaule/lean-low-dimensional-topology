/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.Epstein
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ThreeCapsCircleSide
public import LowDimensionalTopology.Geometry.Surfaces.Topology.NestedDiscBoundaryHomotopy

/-! # Actual circles separating at least two missing cap points on each side

The relative Jordan--Epstein theorem is reused with its original source and
licence in the GraphMinor subtree. Filling one genuine cap makes every loop
in that cap nullhomotopic. If each Jordan side of a simple circle still has a
missing point, the relative disc theorem rules out such a homotopy. The
ambient region need only miss the marked points, not the entire caps; this
is the interface needed by the actual whole Nielsen quotient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface

/-- A full parametrized nullhomotopy of an embedded circle gives the relative
closed disc asserted by Epstein, with precisely that circle as boundary. -/
theorem simpleCircle_nullhomotopic_bounds_disc
    {S : Type*} [TopologicalSpace S] [ConnectedSpace S] [T2Space S]
    (hS : IsClosedSurface S) {Z : Set S} (f : C(Circle, Z))
    (hf : Function.Injective f) (hnull : f.Nullhomotopic) :
    ∃ D : Set S, D ⊆ Z ∧ IsClosedDisc D ∧
      discBd D = range ((ContinuousMap.subtypeVal Z).comp f) := by
  let f₀ : C(Circle, S) := (ContinuousMap.subtypeVal Z).comp f
  have hf₀ : Function.Injective f₀ := fun x y h => hf (Subtype.ext h)
  let e : Circle ≃ₜ range f₀ := (f₀.continuous.isClosedEmbedding hf₀).isEmbedding.toHomeomorph
  have hO : IsOArc (range f₀) := ⟨e⟩
  have hSurf : IsSurface S := ⟨hS.1, hS.2.1, fun x => (hS.2.2 x).isManifoldPoint⟩
  apply epstein_first hSurf hO
    (by rintro _ ⟨z, rfl⟩; exact (f z).property)
    (Set.disjoint_left.mpr (fun x _ hx => hx (hS.2.2 x)))
  obtain ⟨z, ⟨H⟩⟩ := hnull
  refine ⟨e, z.val, z.property,
    ⟨fun p => (H (p.2, p.1)).val, by fun_prop⟩,
    (fun p => (H (p.2, p.1)).property), ?_, ?_⟩
  · intro x
    exact congrArg Subtype.val (H.map_zero_left x)
  · intro x
    exact congrArg Subtype.val (H.map_one_left x)

/-- If every disc bounded by this actual simple circle contains a missing
point, the circle is not nullhomotopic in the specified region. -/
theorem simpleCircle_not_nullhomotopic_of_no_disc
    {S : Type*} [TopologicalSpace S] [ConnectedSpace S] [T2Space S]
    (hS : IsClosedSurface S) {Z : Set S} (f : C(Circle, Z))
    (hf : Function.Injective f)
    (hdisc : ∀ D : Set S, IsClosedDisc D →
      discBd D = range ((ContinuousMap.subtypeVal Z).comp f) → ¬ D ⊆ Z) :
    ¬ f.Nullhomotopic := by
  intro hnull
  obtain ⟨D, hDZ, hD, hb⟩ := simpleCircle_nullhomotopic_bounds_disc hS f hf hnull
  exact hdisc D hD hb hDZ

/-- A circle with at least two missing cap points in every disc it bounds
cannot be freely homotopic to a loop contained in any one genuine cap. The
homotopy is allowed throughout the given region, including cap collars. -/
theorem simpleCircle_not_homotopic_into_cap
    {S : Type*} [TopologicalSpace S] [ConnectedSpace S] [T2Space S]
    (hS : IsClosedSurface S) {ι : Type*} (C : ι → Set S)
    (hC : ∀ i, IsClosedDisc (C i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (p : ι → S) (hp : ∀ i, p i ∈ C i) {Z : Set S}
    (hmiss : ∀ i, p i ∉ Z) (f : C(Circle, Z)) (hf : Function.Injective f)
    (hsides : ∀ D : Set S, IsClosedDisc D →
      discBd D = range ((ContinuousMap.subtypeVal Z).comp f) →
      ∃ i k : ι, i ≠ k ∧ p i ∈ D ∧ p k ∈ D)
    (j : ι) (g : C(Circle, Z)) (hg : ∀ z, (g z).val ∈ C j) :
    ¬ f.Homotopic g := by
  intro H
  let U : Set S := Z ∪ C j
  let incl : C(Z, U) := ⟨fun z => ⟨z.val, Or.inl z.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hgNull : (incl.comp g).Nullhomotopic :=
    closedDisc_circle_nullhomotopic_in_set (hC j) (subset_union_right : C j ⊆ U)
      (incl.comp g) hg
  have hfNull : (incl.comp f).Nullhomotopic := by
    obtain ⟨z, hz⟩ := hgNull
    exact ⟨z, ((ContinuousMap.Homotopic.refl incl).comp H).trans hz⟩
  apply simpleCircle_not_nullhomotopic_of_no_disc hS (incl.comp f)
    (fun x y he => hf (Subtype.ext (congrArg (fun z : U => z.val) he))) ?_ hfNull
  intro D hD hb hDU
  obtain ⟨i, k, hik, hiD, hkD⟩ := hsides D hD hb
  have impossible (l : ι) (hlj : l ≠ j) (hlD : p l ∈ D) : False := by
    rcases hDU hlD with hz | hc
    · exact hmiss l hz
    · exact Set.disjoint_left.mp (hdis hlj) (hp l) hc
  by_cases hij : i = j
  · exact impossible k (fun hkj => hik (hij.trans hkj.symm)) hkD
  · exact impossible i hij hiD

end LowDimensionalTopology.Geometry.Surfaces
