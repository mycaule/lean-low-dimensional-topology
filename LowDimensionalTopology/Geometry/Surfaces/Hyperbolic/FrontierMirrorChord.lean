/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OrderedMirrorCoordinates

/-! Simple chords between supporting lines of a hyperbolic region and a pair of mirrors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

open scoped MatrixGroups

/-- The end of a simple chord, reflected in the opposite mirror, stays
on that mirror's side of the first mirror unless the chord ends on
the reflected first cuff itself. -/
theorem frontier_mirror_chord {U : Set ℍ} (hu : IsOpen U) (hc : IsPreconnected U)
    (R S K A B L : HalfPlaneLine) {p q v : ℍ}
    (hp : R.OrthogonalAt K p) (hq : S.OrthogonalAt K q) (hpq : p ≠ q)
    (hv : v ∈ R.carrier) (hvA : v ∈ A.carrier)
    (hK : K.carrier ⊆ frontier U) (hA : A.carrier ⊆ frontier U) (hB : B.carrier ⊆ frontier U)
    (hD : (S.reflection ∘ R.reflection) '' A.carrier ⊆ frontier U)
    (hdA : Disjoint K.carrier A.carrier) (hdB : Disjoint K.carrier B.carrier)
    (hdD : Disjoint K.carrier ((S.reflection ∘ R.reflection) '' A.carrier))
    (hd : Disjoint A.carrier B.carrier)
    (hd' : Disjoint ((S.reflection ∘ R.reflection) '' A.carrier) B.carrier)
    {x y : ℍ} (hx : x ∈ A.carrier) (hy : y ∈ B.carrier)
    (hxL : x ∈ L.carrier) (hyL : y ∈ L.carrier)
    (hdis : Disjoint L.carrier ((S.reflection ∘ R.reflection) '' L.carrier) ∨
      (S.reflection ∘ R.reflection) '' L.carrier = L.carrier) :
    0 < R.normalTimeAt q * R.normalTimeAt (S.reflection y) := by
  obtain ⟨g,k,hk,_,hKg,hR,hS⟩ := ordered_mirror_coordinates R S K hp hq hpq
  obtain ⟨D,hD'⟩ := Isometry.halfPlane_image_hLine
    (S.reflection_isometry.comp R.reflection_isometry) A
  rw [hD'] at hD hdD hd'
  let f := (g • · : ℍ → ℍ)
  let e : ℍ ≃ₜ ℍ := ⟨MulAction.toPerm g, (realGL_isometry g).continuous,
    (realGL_isometry g⁻¹).continuous⟩
  have hf := (realGL_isometry g).injective
  have hfront (M : HalfPlaneLine) (hm : M.carrier ⊆ frontier U) :
      (M.realGLMap g).carrier ⊆ frontier (f '' U) := by
    rw [M.realGLMap_carrier]
    change _ ⊆ frontier (e '' U)
    rw [← e.image_frontier]
    exact image_mono hm
  have hdg (M N : HalfPlaneLine) (h : Disjoint M.carrier N.carrier) :
      Disjoint (M.realGLMap g).carrier (N.realGLMap g).carrier := by
    rw [M.realGLMap_carrier, N.realGLMap_carrier]
    exact disjoint_image_of_injective hf h
  have hm (M : HalfPlaneLine) {z : ℍ} (h : z ∈ M.carrier) :
      g • z ∈ (M.realGLMap g).carrier := (M.realGLMap_mem_carrier ..).mpr h
  have hdis' : (hLogDilationSL (Real.log k) • · : ℍ → ℍ) '' (L.realGLMap g).carrier =
      f '' ((S.reflection ∘ R.reflection) '' L.carrier) := by
    rw [L.realGLMap_carrier, image_image, image_image]
    simp only [f, ordered_mirror_shift R S g hk hR hS, Function.comp_apply]
  apply ordered_mirror_barrier_sign R S g hk hR hS hv hq.1
  apply frontier_projection_barrier (U := f '' U) (e.isOpenMap _ hu)
    (hc.image f (realGL_isometry g).continuous.continuousOn)
    (hKg ▸ hfront K hK) (A.realGLMap g) (B.realGLMap g) (D.realGLMap g) (L.realGLMap g)
    (hfront A hA) (hfront B hB) (hfront D hD)
    (hKg ▸ hdg K A hdA) (hKg ▸ hdg K B hdB) (hKg ▸ hdg K D hdD)
    (hdg A B hd) (hdg D B hd') (hm A hx) (hm B hy) (hm D (hD' ▸ mem_image_of_mem _ hvA))
    (hm L hxL) (hm L hyL) (Real.log_pos hk)
  · rw [ordered_mirror_shift R S g hk hR hS]
    exact hm D (hD' ▸ mem_image_of_mem _ hx)
  · rw [hdis', L.realGLMap_carrier]
    exact hdis.imp (disjoint_image_of_injective hf) (congrArg (f '' ·))

end LowDimensionalTopology.Geometry.Hyperbolic
