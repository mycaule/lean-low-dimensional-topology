/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionTransport

/-! The original full marked transport sends each reference global cuff
onto the specified same-label target global cuff as an actual point set.
Its actual closed intrinsic-copy maps and projection squares produce this
fact, and the resulting cuff homeomorphism is the literal original map
restricted to that cuff. No geodesic image or map equality is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

private theorem intrinsic_cuff_subtype_image
    {Y : Type} [TopologicalSpace Y] {S : RiemannSurface Y}
    {N : HyperbolicSurfaceModel S} {C : Set Y} {cuff : Fin 3 → OriginalClosedGeodesic N}
    (D : OriginalFNIntrinsicPants N C cuff) (i : Fin 3) :
    (Subtype.val : closure D.kernel → D.Extension) ''
      {x : closure D.kernel | x.val ∈ range (D.cuff i).curve} = range (D.cuff i).curve := by
  have hc : range (D.cuff i).curve ⊆ closure D.kernel := by
    have h : range (D.cuff i).curve ∈ range (fun j => range (D.cuff j).curve) := mem_range_self i
    rw [D.frontier_census] at h
    obtain ⟨x, _hx, he⟩ := h
    rw [← he]
    exact (connectedComponentIn_subset _ _).trans frontier_subset_closure
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨⟨y, hc hy⟩, hy, rfl⟩

/-- The actual homeomorphism in any full marked transport sends every
reference global cuff onto its prescribed target global cuff, with its
original label. This follows from the actual intrinsic closed cuff maps
and their projection squares; it is stronger than the free-class field. -/
theorem OriginalFNMarkedTransport.map_image_cuff
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0,0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}
    (t : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3)) :
    t.map '' range (D₀.cuff j).curve = range (D.cuff j).curve := by
  let s : Fin (3 * g - 3) × Fin 2 := (j, 0)
  let a := (inc.copy s).1
  let i := (inc.copy s).2
  let A := {x : closure (D₀.pants a).kernel | x.val ∈ range ((D₀.pants a).cuff i).curve}
  let B := {x : closure (D.pants a).kernel | x.val ∈ range ((D.pants a).cuff i).curve}
  have hj : (inc.copy.symm (a, i)).1 = j := congrArg Prod.fst (inc.copy.symm_apply_apply s)
  have hsrc : (D₀.pants a).projection '' range ((D₀.pants a).cuff i).curve =
      range (D₀.cuff j).curve := by
    have h := (D₀.pants a).projection_image_cuff i
    rwa [hj] at h
  have htgt : (D.pants a).projection '' range ((D.pants a).cuff i).curve =
      range (D.cuff j).curve := by
    have h := (D.pants a).projection_image_cuff i
    rwa [hj] at h
  calc
    t.map '' range (D₀.cuff j).curve =
        t.map '' ((D₀.pants a).projection '' (Subtype.val '' A)) := by
      rw [intrinsic_cuff_subtype_image, hsrc]
    _ = (fun x : closure (D₀.pants a).kernel => t.map ((D₀.pants a).projection x.val)) '' A := by
      rw [image_image, image_image]
    _ = (fun x : closure (D₀.pants a).kernel =>
        (D.pants a).projection ((t.closureMap a) x).val) '' A := by
      congr 1
      exact funext (fun x => (t.closure_projection a x).symm)
    _ = (D.pants a).projection '' (Subtype.val '' ((t.closureMap a) '' A)) := by
      rw [image_image, image_image]
    _ = (D.pants a).projection '' (Subtype.val '' B) := by rw [t.closure_cuff a i]
    _ = range (D.cuff j).curve := by rw [intrinsic_cuff_subtype_image, htgt]

/-- Restrict the actual marked-transport homeomorphism to its exact
prescribed original global cuff, retaining its literal point map. -/
def OriginalFNMarkedTransport.cuffHomeomorph
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0,0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}
    (t : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3)) :
    range (D₀.cuff j).curve ≃ₜ range (D.cuff j).curve :=
  (t.map.image _).trans (Homeomorph.setCongr (t.map_image_cuff j))

end LowDimensionalTopology.Geometry.Teichmuller
