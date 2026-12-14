/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.DehnAmbientHomeomorph
public import Mathlib.Topology.Homotopy.Basic

/-! Jointly continuous identity extensions of parameterized maps supported
inside a closed embedded annulus. Only the open annular interior is used
for gluing, so the resulting homotopies act on the unchanged ambient space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Extend values on a closed embedded set using a specified outside
function. This form also permits a scalar outside function. -/
def closedEmbeddingValueExtension
    {Z X Y : Type*} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    (e : Z → X) (he : Topology.IsClosedEmbedding e) (f : Z → Y) (g : X → Y) : X → Y := by
  classical
  exact fun x => if hx : x ∈ range e then f (he.isEmbedding.toHomeomorph.symm ⟨x, hx⟩) else g x

@[simp] theorem closedEmbeddingValueExtension_apply_image
    {Z X Y : Type*} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    (e : Z → X) (he : Topology.IsClosedEmbedding e) (f : Z → Y) (g : X → Y) (z : Z) :
    closedEmbeddingValueExtension e he f g (e z) = f z := by
  classical
  simp only [closedEmbeddingValueExtension, mem_range_self, dite_true]
  have hh : he.isEmbedding.toHomeomorph.symm ⟨e z, mem_range_self z⟩ = z :=
    he.isEmbedding.toHomeomorph.symm_apply_apply z
  rw [hh]

@[simp] theorem closedEmbeddingValueExtension_apply_not_mem
    {Z X Y : Type*} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    (e : Z → X) (he : Topology.IsClosedEmbedding e) (f : Z → Y) (g : X → Y)
    {x : X} (hx : x ∉ range e) : closedEmbeddingValueExtension e he f g x = g x := by
  classical
  simp only [closedEmbeddingValueExtension, hx, dite_false]

/-- Scalar or vector values on a closed embedded set glue continuously
to an outside function when they agree off its open interior. -/
theorem continuous_closedEmbeddingValueExtension
    {Z X Y : Type*} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    (e : Z → X) (he : Topology.IsClosedEmbedding e) (U : Set Z)
    (hU : IsOpen (e '' U)) (f : C(Z, Y)) (g : X → Y)
    (hg : ContinuousOn g (e '' U)ᶜ) (hfix : ∀ z, z ∉ U → f z = g (e z)) :
    Continuous (closedEmbeddingValueExtension e he f g) := by
  classical
  let E := he.isEmbedding.toHomeomorph
  have hC : ContinuousOn (closedEmbeddingValueExtension e he f g) (range e) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun x : range e => f (E.symm x)) := by fun_prop
    apply hc.congr
    intro x
    change f (E.symm x) = closedEmbeddingValueExtension e he f g x.val
    simp only [closedEmbeddingValueExtension, x.property, dite_true, E]
  have hB : EqOn (closedEmbeddingValueExtension e he f g) g (e '' U)ᶜ := by
    intro x hx
    by_cases hm : x ∈ range e
    · let z := E.symm ⟨x, hm⟩
      have hez : e z = x := congrArg Subtype.val (E.apply_symm_apply ⟨x, hm⟩)
      have hz : z ∉ U := fun hu => hx ⟨z, hu, hez⟩
      rw [← hez, closedEmbeddingValueExtension_apply_image, hfix z hz]
    · exact closedEmbeddingValueExtension_apply_not_mem e he f g hm
  have hc := hC.union_of_isClosed (hg.congr hB) he.isClosed_range hU.isClosed_compl
  apply continuousOn_univ.mp
  apply hc.mono
  intro x _
  by_cases hx : x ∈ range e
  · exact Or.inl hx
  · right
    rintro ⟨z, _hz, hez⟩
    exact hx ⟨z, hez⟩

/-- Extend a parameterized map on a closed embedded set by the ambient
identity outside its image. -/
def closedEmbeddingParameterExtension
    {T Z X : Type*} [TopologicalSpace T] [TopologicalSpace Z] [TopologicalSpace X]
    (e : Z → X) (he : Topology.IsClosedEmbedding e) (H : T × Z → X) : T × X → X := by
  classical
  exact fun p => if hx : p.2 ∈ range e then
    H (p.1, he.isEmbedding.toHomeomorph.symm ⟨p.2, hx⟩) else p.2

/-- On the original embedded set, the extension is the supplied map. -/
@[simp] theorem closedEmbeddingParameterExtension_apply_image
    {T Z X : Type*} [TopologicalSpace T] [TopologicalSpace Z] [TopologicalSpace X]
    (e : Z → X) (he : Topology.IsClosedEmbedding e) (H : T × Z → X)
    (t : T) (z : Z) : closedEmbeddingParameterExtension e he H (t, e z) = H (t, z) := by
  classical
  simp only [closedEmbeddingParameterExtension, mem_range_self, dite_true]
  have hh : he.isEmbedding.toHomeomorph.symm ⟨e z, mem_range_self z⟩ = z :=
    he.isEmbedding.toHomeomorph.symm_apply_apply z
  rw [hh]

/-- Outside the whole embedded set the extension is the ambient identity. -/
@[simp] theorem closedEmbeddingParameterExtension_apply_not_mem
    {T Z X : Type*} [TopologicalSpace T] [TopologicalSpace Z] [TopologicalSpace X]
    (e : Z → X) (he : Topology.IsClosedEmbedding e) (H : T × Z → X)
    (t : T) {x : X} (hx : x ∉ range e) :
    closedEmbeddingParameterExtension e he H (t, x) = x := by
  classical
  simp only [closedEmbeddingParameterExtension, hx, dite_false]

/-- A continuous family fixed off the designated open interior extends
jointly continuously by identity in the ambient space. -/
theorem continuous_closedEmbeddingParameterExtension
    {T Z X : Type*} [TopologicalSpace T] [TopologicalSpace Z] [TopologicalSpace X]
    (e : Z → X) (he : Topology.IsClosedEmbedding e) (U : Set Z)
    (hU : IsOpen (e '' U)) (H : C(T × Z, X))
    (hfix : ∀ t z, z ∉ U → H (t, z) = e z) :
    Continuous (closedEmbeddingParameterExtension e he H) := by
  classical
  let E := he.isEmbedding.toHomeomorph
  let K : Set (T × X) := {p | p.2 ∈ range e}
  let V : Set (T × X) := {p | p.2 ∈ e '' U}
  have hK : IsClosed K := he.isClosed_range.preimage continuous_snd
  have hV : IsOpen V := hU.preimage continuous_snd
  have hC : ContinuousOn (closedEmbeddingParameterExtension e he H) K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun p : K => H (p.val.1, E.symm ⟨p.val.2, p.property⟩)) := by
      fun_prop
    apply hc.congr
    intro p
    change H (p.val.1, E.symm ⟨p.val.2, p.property⟩) =
      closedEmbeddingParameterExtension e he H p.val
    have hp : p.val.2 ∈ range e := p.property
    simp only [closedEmbeddingParameterExtension, hp, dite_true, E]
  have hB : EqOn (closedEmbeddingParameterExtension e he H) Prod.snd Vᶜ := by
    intro p hp
    by_cases hx : p.2 ∈ range e
    · let z := E.symm ⟨p.2, hx⟩
      have hez : e z = p.2 := congrArg Subtype.val (E.apply_symm_apply ⟨p.2, hx⟩)
      have hz : z ∉ U := by
        intro hz
        exact hp ⟨z, hz, hez⟩
      change closedEmbeddingParameterExtension e he H (p.1, p.2) = p.2
      rw [← hez, closedEmbeddingParameterExtension_apply_image, hfix p.1 z hz]
    · exact closedEmbeddingParameterExtension_apply_not_mem e he H p.1 hx
  have hc := hC.union_of_isClosed
    (continuous_snd.continuousOn.congr hB) hK hV.isClosed_compl
  apply continuousOn_univ.mp
  apply hc.mono
  intro p _
  by_cases hx : p.2 ∈ range e
  · exact Or.inl hx
  · right
    rintro ⟨z, _hz, hez⟩
    exact hx ⟨z, hez⟩

/-- A homotopy on a closed embedded annulus fixed on both edge circles
extends by identity to a homotopy between the actual ambient maps. -/
theorem homotopic_of_closed_annulus_homotopy
    {X : Type*} [TopologicalSpace X]
    (e : Circle × I → X) (he : Topology.IsClosedEmbedding e)
    (hopen : IsOpen (e '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (f g : C(X, X)) (H : C(I × (Circle × I), X))
    (hzero : ∀ p, H (0, p) = f (e p)) (hone : ∀ p, H (1, p) = g (e p))
    (hbd : ∀ t s (u : I), u = 0 ∨ u = 1 → H (t, (s, u)) = e (s, u))
    (hf : ∀ x, x ∉ range e → f x = x) (hg : ∀ x, x ∉ range e → g x = x) :
    ContinuousMap.Homotopic f g := by
  let F := closedEmbeddingParameterExtension e he H
  have hc : Continuous F := by
    apply continuous_closedEmbeddingParameterExtension e he _ hopen H
    rintro t ⟨s, u⟩ hu
    apply hbd t s u
    have hcase : (u : ℝ) ≤ 0 ∨ 1 ≤ (u : ℝ) := by
      by_contra h
      push Not at h
      exact hu ⟨h.1, h.2⟩
    rcases hcase with h | h
    · exact Or.inl (Subtype.ext (le_antisymm h u.property.1))
    · exact Or.inr (Subtype.ext (le_antisymm u.property.2 h))
  refine ⟨{ toContinuousMap := ⟨F, hc⟩, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      exact (closedEmbeddingParameterExtension_apply_image e he H 0 p).trans (hzero p)
    · exact (closedEmbeddingParameterExtension_apply_not_mem e he H 0 hx).trans (hf x hx).symm
  · intro x
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      exact (closedEmbeddingParameterExtension_apply_image e he H 1 p).trans (hone p)
    · exact (closedEmbeddingParameterExtension_apply_not_mem e he H 1 hx).trans (hg x hx).symm

end LowDimensionalTopology.Geometry.Surfaces
