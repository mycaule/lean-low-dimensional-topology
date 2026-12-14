/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsMirrorRegion

/-! After folding around one cuff, a simple chord lands on an adjacent cuff or the reflected cuff. -/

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

/-- Simplicity only tests translates under the orientation preserving
subgroup. There is no disjointness requirement for individual reflections. -/
def SimpleLineModulo (G : Subgroup (ℍ ≃ᵢ ℍ)) (L : HalfPlaneLine) : Prop :=
  ∀ g ∈ G, Disjoint L.carrier (g '' L.carrier) ∨ g '' L.carrier = L.carrier

theorem SimpleLineModulo.image {L D : HalfPlaneLine} (hs : SimpleLineModulo G L)
    {g : ℍ ≃ᵢ ℍ} (hg : g ∈ Subgroup.normalizer (G : Set (ℍ ≃ᵢ ℍ)))
    (hD : g '' L.carrier = D.carrier) : SimpleLineModulo G D := by
  intro h hh
  have he : g '' ((g⁻¹ * h * g) '' L.carrier) = h '' D.carrier := by
    rw [← hD, image_image, image_image]
    apply image_congr
    intro z _
    change g (g.symm (h (g z))) = _
    exact g.apply_symm_apply _
  have h' := hs _ ((Subgroup.mem_normalizer_iff''.mp hg h).mp hh)
  rw [← he, ← hD]
  exact h'.imp (disjoint_image_of_injective g.injective) (congrArg (g '' ·))

private theorem normal_mul_transfer {a b c : ℝ} (h : 0 < a * b) (h' : 0 < b * c) :
    0 < a * c := by
  have he : 0 < a * c * b ^ 2 := by
    convert mul_pos h h' using 1
    ring
  exact pos_of_mul_pos_left he (sq_nonneg _)

include P

private theorem PantsMirrorRegion.reflected_sign
    (i j : Fin 3) (hj : j ≠ op i) (B L : HalfPlaneLine) (hs : SimpleLineModulo G L)
    (hB : B.carrier ⊆ frontier U) (hd : Disjoint (C i).carrier B.carrier)
    {x y : ℍ} (hx : x ∈ (C i).carrier) (hy : y ∈ B.carrier)
    (hxL : x ∈ L.carrier) (hyL : y ∈ L.carrier)
    (hne : ∀ k, y ∉ (C k).carrier) (hno : (R (op i)).reflection y ∉ (C i).carrier) :
    0 < (R j).normalTimeAt w * (R j).normalTimeAt ((R (op i)).reflection y) := by
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ j ≠ op k := by
    exact (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ j ≠ op k) i j
  have hko : op i ≠ op k :=
    (by decide : ∀ i k : Fin 3, k ≠ i → op i ≠ op k) i k hki
  obtain ⟨p,hp⟩ := P.foot k j hkj
  obtain ⟨q,hq⟩ := P.foot k (op i) hko
  obtain ⟨v,hv⟩ := P.foot i j hj
  have hq' := P.sides j (op i) hj q hq.1
  have hpq : p ≠ q := by
    rintro rfl
    exact right_ne_zero_of_mul hq'.ne' (((R j).normalTimeAt_eq_zero_iff _).mpr hp.1)
  have hKB := supporting_lines_disjoint P.opened P.conn (C k) B (P.boundary k) hB
    (fun he => hne k (he ▸ hy))
  let S := R (op i)
  have he : (S.reflection ∘ (R j).reflection) '' (C i).carrier =
      S.reflection '' (C i).carrier := by rw [image_comp, (R j).reflection_perpendicular_image _ hv]
  have hf := S.reflection_frontier_image (P.mirror (op i))
  have hD : S.reflection '' (C i).carrier ⊆ frontier U :=
    (image_mono (P.boundary i)).trans hf.subset
  have hdD : Disjoint (C k).carrier (S.reflection '' (C i).carrier) := by
    have h := disjoint_image_of_injective S.reflection_involutive.injective (P.separated hki)
    rwa [S.reflection_perpendicular_image _ hq] at h
  have hd' : Disjoint (S.reflection '' (C i).carrier) B.carrier := by
    obtain ⟨D,hD'⟩ := Isometry.halfPlane_image_hLine S.reflection_isometry (C i)
    rw [hD'] at hD ⊢
    apply supporting_lines_disjoint P.opened P.conn D B hD hB
    intro he'
    rw [he'] at hD'
    obtain ⟨z,hz,rfl⟩ := hD'.symm ▸ hy
    exact hno (by rw [S.reflection_involutive]; exact hz)
  apply normal_mul_transfer hq'
  apply frontier_mirror_chord P.opened P.conn (R j) S (C k) (C i) B L hp hq hpq hv.1 hv.2.1
    (P.boundary k) (P.boundary i) hB (he.symm ▸ hD) (P.separated hki) hKB (he.symm ▸ hdD)
    hd (he.symm ▸ hd') hx hy hxL hyL
  exact hs _ (P.product (op i) j)

/-- When the terminal point has already been folded between the two
incident mirrors, its entire boundary line is one of three choices. -/
theorem PantsMirrorRegion.folded_chord
    (i : Fin 3) (B L : HalfPlaneLine) (hs : SimpleLineModulo G L)
    (hB : B.carrier ⊆ frontier U) (hd : Disjoint (C i).carrier B.carrier)
    {x y : ℍ} (hx : x ∈ (C i).carrier) (hy : y ∈ B.carrier)
    (hxL : x ∈ L.carrier) (hyL : y ∈ L.carrier)
    (hf : ∀ j, j ≠ op i → 0 ≤ (R j).normalTimeAt w * (R j).normalTimeAt y) :
    (∃ k, k ≠ i ∧ B = C k) ∨ B.carrier = (R (op i)).reflection '' (C i).carrier := by
  let S := R (op i)
  have hS := S.reflection_frontier_image (P.mirror (op i))
  have hdn (k : Fin 3) (hk : y ∈ (C k).carrier) : k ≠ i ∧ B = C k := by
    refine ⟨fun he => disjoint_left.mp hd (he ▸ hk) hy,?_⟩
    by_contra hn
    exact disjoint_left.mp
      (supporting_lines_disjoint P.opened P.conn B _ hB (P.boundary k) hn) hy hk
  by_cases h : ∃ k, y ∈ (C k).carrier
  · obtain ⟨k,hk⟩ := h
    exact Or.inl ⟨k,hdn k hk⟩
  push Not at h
  by_cases hs' : S.reflection y ∈ (C i).carrier
  · right
    obtain ⟨D,hD⟩ := Isometry.halfPlane_image_hLine S.reflection_isometry (C i)
    rw [show (R (op i)).reflection = S.reflection from rfl,hD]
    have hfD : D.carrier ⊆ frontier U := hD ▸ (image_mono (P.boundary i)).trans hS.subset
    have hBD : B = D := by
      by_contra hn
      apply disjoint_left.mp (supporting_lines_disjoint P.opened P.conn B D hB hfD hn) hy
      rw [← hD]
      exact ⟨_,hs',S.reflection_involutive _⟩
    rw [hBD]
  have hneg : S.normalTimeAt w * S.normalTimeAt y < 0 := by
    by_contra! hh
    apply not_exists.mpr h
    exact P.chamber y (hB hy) (fun j => by
      by_cases hj : j = op i
      · subst j; exact hh
      · exact hf j hj)
  have hh : S.normalTimeAt (S.reflection y) = -S.normalTimeAt y := by
    have he := triangleArea_reflection_cosh S y y
    have he' := triangleArea_reflection_cosh S y (S.reflection y)
    rw [S.reflection_involutive] at he'
    have hn := right_ne_zero_of_mul hneg.ne
    apply mul_left_cancel₀ hn
    linarith
  obtain ⟨k,hk⟩ := P.chamber (S.reflection y) (hS ▸ mem_image_of_mem _ (hB hy)) (fun j => by
    by_cases hj : j = op i
    · subst j
      change 0 ≤ S.normalTimeAt w * S.normalTimeAt (S.reflection y)
      rw [hh,mul_neg]
      exact (neg_pos.mpr hneg).le
    · exact (P.reflected_sign i j hj B L hs hB hd hx hy hxL hyL h hs').le)
  have hki : k ≠ i := fun he => hs' (he ▸ hk)
  have hne : op i ≠ op k :=
    (by decide : ∀ i k : Fin 3, k ≠ i → op i ≠ op k) i k hki
  obtain ⟨v,hv⟩ := P.foot k (op i) hne
  apply False.elim
  apply h k
  rw [← S.reflection_perpendicular_image _ hv]
  exact ⟨_,hk,S.reflection_involutive _⟩

end LowDimensionalTopology.Geometry.Hyperbolic
