/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.MirrorOrbitFolding
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FrontierMirrorChord

/-! The reflection chamber of a pair of pants, indexed by the original peripheral words. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian


local notation "σ" => halfPlaneLineReflectionIsometry
local notation "op" => (![2,1,0] : Fin 3 → Fin 3)

/-- The three labels of the cuffs are in the order of the original
peripheral words. The opposite mirror of cuff `i` is mirror `2-i`. -/
structure PantsMirrorRegion (U : Set ℍ) (G : Subgroup (ℍ ≃ᵢ ℍ))
    (R C : Fin 3 → HalfPlaneLine) (w : ℍ) : Prop where
  opened : IsOpen U
  conn : IsPreconnected U
  discrete : DiscreteTopology G
  preserve : ∀ g ∈ G, g '' U = U
  mirror : ∀ i, (R i).reflection '' U = U
  product : ∀ i j, σ (R i) * σ (R j) ∈ G
  normalizes : ∀ i, σ (R i) ∈ Subgroup.normalizer (G : Set (ℍ ≃ᵢ ℍ))
  center : ∀ i, (R i).normalTimeAt w ≠ 0
  sides : ∀ i j, i ≠ j → ∀ x ∈ (R j).carrier,
    0 < (R i).normalTimeAt w * (R i).normalTimeAt x
  boundary : ∀ i, (C i).carrier ⊆ frontier U
  separated : Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier)
  foot : ∀ i j, j ≠ op i → ∃ v, (R j).OrthogonalAt (C i) v
  chamber : ∀ z ∈ frontier U, (∀ j, 0 ≤ (R j).normalTimeAt w * (R j).normalTimeAt z) →
    ∃ i, z ∈ (C i).carrier

variable {U : Set ℍ} {G : Subgroup (ℍ ≃ᵢ ℍ)}
  {R C : Fin 3 → HalfPlaneLine} {w : ℍ} (P : PantsMirrorRegion U G R C w)

def pantsMirrorOrbit (G : Subgroup (ℍ ≃ᵢ ℍ)) (R : Fin 3 → HalfPlaneLine) :
    Set (ℍ ≃ᵢ ℍ) := {g | g ∈ G ∨ ∀ i, σ (R i) * g ∈ G}

include P

theorem PantsMirrorRegion.fold (T : Set (ℍ ≃ᵢ ℍ)) (ht : 1 ∈ T) (z : ℍ) :
    ∃ g ∈ pantsMirrorOrbit G R, g ∈ T ∧
      ∀ j, σ (R j) * g ∈ T → 0 ≤ (R j).normalTimeAt w * (R j).normalTimeAt (g z) := by
  let _ := P.discrete
  obtain ⟨g,⟨hg,htg⟩,h⟩ := mirror_orbit_folding G (σ (R 0))
    (pantsMirrorOrbit G R ∩ T) ⟨Or.inl G.one_mem,ht⟩
    (fun _ h => Or.imp_right (fun h' => h' 0) h.1) w z
  refine ⟨g,hg,htg,fun j hj => h (R j) ⟨?_, hj⟩⟩
  rcases hg with hg | hg
  · exact Or.inr fun i => by rw [← mul_assoc]; exact G.mul_mem (P.product i j) hg
  · exact Or.inl (hg j)

theorem PantsMirrorRegion.orbit_properties {g : ℍ ≃ᵢ ℍ} (hg : g ∈ pantsMirrorOrbit G R) :
    g '' frontier U = frontier U ∧ g ∈ Subgroup.normalizer (G : Set (ℍ ≃ᵢ ℍ)) := by
  suffices hh : g '' U = U ∧ g ∈ Subgroup.normalizer (G : Set (ℍ ≃ᵢ ℍ)) by
    have he := g.toHomeomorph.image_frontier U
    change g '' frontier U = frontier (g '' U) at he
    rw [hh.1] at he
    exact ⟨he,hh.2⟩
  rcases hg with h | h
  · exact ⟨P.preserve _ h,G.le_normalizer h⟩
  let s := σ (R 0)
  have hsq : s * s = 1 := by
    apply IsometryEquiv.ext
    exact (R 0).reflection_involutive
  have hs : s * (s * g) = g := by rw [← mul_assoc,hsq,one_mul]
  constructor
  · have he : s '' ((s * g) '' U) = U := by rw [P.preserve _ (h 0)]; exact P.mirror 0
    rw [← hs]
    exact (image_comp s (s * g) U).trans he
  · rw [← hs]
    exact Subgroup.mul_mem _ (P.normalizes 0) (G.le_normalizer (h 0))

theorem PantsMirrorRegion.initial_deck (A : HalfPlaneLine) (hA : A.carrier ⊆ frontier U) :
    ∃ g ∈ G, ∃ i, g '' A.carrier = (C i).carrier := by
  obtain ⟨f,_,hr⟩ := A.exists_isometric_param
  have hx : f 0 ∈ A.carrier := hr ▸ mem_range_self _
  obtain ⟨g,hg,_,hz⟩ := P.fold univ (mem_univ _) (f 0)
  obtain ⟨hf,_⟩ := P.orbit_properties hg
  obtain ⟨i,hi⟩ := P.chamber _ (hf ▸ mem_image_of_mem g (hA hx)) (fun j => hz j (mem_univ _))
  obtain ⟨D,hD⟩ := Isometry.halfPlane_image_hLine g.isometry A
  have hd : D.carrier ⊆ frontier U := by
    rw [← hD, ← hf]
    exact image_mono hA
  have hDi : D = C i := by
    by_contra hne
    exact disjoint_left.mp (supporting_lines_disjoint P.opened P.conn D (C i) hd
      (P.boundary i) hne) (hD ▸ mem_image_of_mem g hx) hi
  rw [hDi] at hD
  rcases hg with hg | hg
  · exact ⟨g,hg,i,hD⟩
  obtain ⟨j,hj⟩ := exists_ne (op i)
  obtain ⟨v,hv⟩ := P.foot i j hj
  refine ⟨_,hg j,i,?_⟩
  change ((R j).reflection ∘ g) '' _ = _
  rw [image_comp, hD, (R j).reflection_perpendicular_image _ hv]

theorem PantsMirrorRegion.fold_at_cuff (i : Fin 3) (z : ℍ) :
    ∃ g ∈ pantsMirrorOrbit G R, g '' (C i).carrier = (C i).carrier ∧
      ∀ j, j ≠ op i → 0 ≤ (R j).normalTimeAt w * (R j).normalTimeAt (g z) := by
  obtain ⟨g,hg,hC,hs⟩ := P.fold {g : ℍ ≃ᵢ ℍ | g '' (C i).carrier = (C i).carrier}
    (show (id : ℍ → ℍ) '' _ = _ from image_id _) z
  refine ⟨g,hg,hC,fun j hj => hs j ?_⟩
  change ((R j).reflection ∘ g) '' _ = _
  obtain ⟨v,hv⟩ := P.foot i j hj
  rw [image_comp, show g '' _ = _ from hC, (R j).reflection_perpendicular_image _ hv]

end LowDimensionalTopology.Geometry.Hyperbolic
