/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsFoldedChord

/-! Standard forms of simple chords under the orientation preserving pants group. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian


local notation "σ" => halfPlaneLineReflectionIsometry
local notation "op" => (![2,1,0] : Fin 3 → Fin 3)


variable {U : Set ℍ} {G : Subgroup (ℍ ≃ᵢ ℍ)}
  {R C : Fin 3 → HalfPlaneLine} {w : ℍ} (P : PantsMirrorRegion U G R C w)

/-- An ordered pair of complete lifts is either a seam pair or a
return over the opposite mirror, allowing both orders for the return. -/
def StandardPantsPair (R C : Fin 3 → HalfPlaneLine) (A B : Set ℍ) : Prop :=
  (∃ i k, i ≠ k ∧ A = (C i).carrier ∧ B = (C k).carrier) ∨
  ∃ i, (A = (C i).carrier ∧ B = (R (op i)).reflection '' (C i).carrier) ∨
       (B = (C i).carrier ∧ A = (R (op i)).reflection '' (C i).carrier)

include P

private theorem PantsMirrorRegion.standard_deck
    (i : Fin 3) (B : HalfPlaneLine)
    (h : (∃ k, k ≠ i ∧ B = C k) ∨ B.carrier = (R (op i)).reflection '' (C i).carrier)
    (A₀ B₀ : Set ℍ) {g : ℍ ≃ᵢ ℍ} (hg : g ∈ pantsMirrorOrbit G R)
    (hA : g '' A₀ = (C i).carrier) (hB : g '' B₀ = B.carrier) :
    ∃ a ∈ G, StandardPantsPair R C (a '' A₀) (a '' B₀) := by
  rcases hg with hg | hg
  · refine ⟨g,hg,?_⟩
    rw [hA,hB]
    rcases h with ⟨k,hki,rfl⟩ | h
    · exact Or.inl ⟨i,k,hki.symm,rfl,rfl⟩
    · exact Or.inr ⟨i,Or.inl ⟨rfl,h⟩⟩
  rcases h with ⟨k,hki,rfl⟩ | h
  · obtain ⟨j,hj,hj'⟩ := (by decide :
      ∀ i k : Fin 3, ∃ j, j ≠ op i ∧ j ≠ op k) i k
    obtain ⟨v,hv⟩ := P.foot i j hj
    obtain ⟨t,ht⟩ := P.foot k j hj'
    refine ⟨_, hg j, Or.inl ⟨i,k,hki.symm,?_,?_⟩⟩
    · change ((R j).reflection ∘ g) '' _ = _
      rw [image_comp,hA,(R j).reflection_perpendicular_image _ hv]
    · change ((R j).reflection ∘ g) '' _ = _
      rw [image_comp,hB,(R j).reflection_perpendicular_image _ ht]
  · let S := R (op i)
    refine ⟨_,hg (op i),Or.inr ⟨i,Or.inr ⟨?_,?_⟩⟩⟩
    · change (S.reflection ∘ g) '' _ = _
      rw [image_comp,hB,h]
      exact (image_comp S.reflection S.reflection (C i).carrier).symm.trans
        (by rw [S.reflection_involutive.comp_self, image_id])
    · change (S.reflection ∘ g) '' _ = _
      rw [image_comp,hA]

private theorem PantsMirrorRegion.chord_from_cuff
    (i : Fin 3) (B L : HalfPlaneLine) (hs : SimpleLineModulo G L)
    (hB : B.carrier ⊆ frontier U) (hd : Disjoint (C i).carrier B.carrier)
    {x y : ℍ} (hx : x ∈ (C i).carrier) (hy : y ∈ B.carrier)
    (hxL : x ∈ L.carrier) (hyL : y ∈ L.carrier) :
    ∃ a ∈ G, StandardPantsPair R C (a '' (C i).carrier) (a '' B.carrier) := by
  obtain ⟨g,hg,hi,hf⟩ := P.fold_at_cuff i y
  obtain ⟨hu,hn⟩ := P.orbit_properties hg
  obtain ⟨D,hD⟩ := Isometry.halfPlane_image_hLine g.isometry B
  obtain ⟨M,hM⟩ := Isometry.halfPlane_image_hLine g.isometry L
  have hD' : D.carrier ⊆ frontier U := hD ▸ (image_mono hB).trans hu.subset
  have hd' := disjoint_image_of_injective g.injective hd
  rw [hi,hD] at hd'
  exact P.standard_deck i D (P.folded_chord i D M (hs.image hn hM) hD' hd'
    (hi ▸ mem_image_of_mem g hx) (hD ▸ mem_image_of_mem g hy)
    (hM ▸ mem_image_of_mem g hxL) (hM ▸ mem_image_of_mem g hyL) hf) _ _ hg hi hD

/-- One and the same deck transformation puts both entire endpoint
lines in standard position. The chord need not itself be perpendicular. -/
theorem PantsMirrorRegion.simple_chord (A B L : HalfPlaneLine) (hs : SimpleLineModulo G L)
    (hA : A.carrier ⊆ frontier U) (hB : B.carrier ⊆ frontier U)
    (hd : Disjoint A.carrier B.carrier) {x y : ℍ} (hx : x ∈ A.carrier) (hy : y ∈ B.carrier)
    (hxL : x ∈ L.carrier) (hyL : y ∈ L.carrier) :
    ∃ a ∈ G, StandardPantsPair R C (a '' A.carrier) (a '' B.carrier) := by
  obtain ⟨g,hg,i,hi⟩ := P.initial_deck A hA
  obtain ⟨hu,hn⟩ := P.orbit_properties (g := g) (Or.inl hg)
  obtain ⟨D,hD⟩ := Isometry.halfPlane_image_hLine g.isometry B
  obtain ⟨M,hM⟩ := Isometry.halfPlane_image_hLine g.isometry L
  have hD' : D.carrier ⊆ frontier U := hD ▸ (image_mono hB).trans hu.subset
  have hd' := disjoint_image_of_injective g.injective hd
  rw [hi,hD] at hd'
  obtain ⟨a,ha,h⟩ := P.chord_from_cuff i D M (hs.image hn hM) hD' hd'
    (hi ▸ mem_image_of_mem g hx) (hD ▸ mem_image_of_mem g hy)
    (hM ▸ mem_image_of_mem g hxL) (hM ▸ mem_image_of_mem g hyL)
  refine ⟨_,G.mul_mem ha hg,?_⟩
  change StandardPantsPair R C ((a ∘ g) '' _) ((a ∘ g) '' _)
  rwa [image_comp,image_comp,hi,hD]

end LowDimensionalTopology.Geometry.Hyperbolic
