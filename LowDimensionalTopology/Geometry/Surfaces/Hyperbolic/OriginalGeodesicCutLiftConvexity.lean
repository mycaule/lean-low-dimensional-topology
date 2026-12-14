/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftConvexity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicPantsDecomposition

/-! Every actual component of an original geodesic cut lifts to a genuine
convex chamber. The complete line arrangement is obtained from actual
full-period covering axes and deck matrices. No pants classification,
finiteness or boundary-census premise is needed for this convexity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- Passing from a set to one of its actual components does not split
any component of its continuous preimage that already lies over that
component. No path-lifting or local-connectivity certificate is needed. -/
theorem connectedComponentIn_preimage_connectedComponentIn
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : Y → Z) (hf : Continuous f) (V : Set Z) (x : Z) (y : Y)
    (hy : f y ∈ connectedComponentIn V x) :
    connectedComponentIn (f ⁻¹' connectedComponentIn V x) y =
      connectedComponentIn (f ⁻¹' V) y := by
  have hyV : y ∈ f ⁻¹' V := connectedComponentIn_subset V x hy
  apply subset_antisymm
    (connectedComponentIn_mono y (fun _ hu => connectedComponentIn_subset V x hu))
  have hconn : IsPreconnected (f '' connectedComponentIn (f ⁻¹' V) y) :=
    isPreconnected_connectedComponentIn.image f hf.continuousOn
  have himage : f '' connectedComponentIn (f ⁻¹' V) y ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact connectedComponentIn_subset (f ⁻¹' V) y hz
  have hmem : f y ∈ f '' connectedComponentIn (f ⁻¹' V) y :=
    mem_image_of_mem f (mem_connectedComponentIn hyV)
  have hsub : f '' connectedComponentIn (f ⁻¹' V) y ⊆ connectedComponentIn V x := by
    rw [connectedComponentIn_eq hy]
    exact hconn.subset_connectedComponentIn hmem himage
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hyV) (fun z hz => hsub (mem_image_of_mem f hz))

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))

/-- The inverse image of the entire original geodesic cut is the union
of its complete native covering lines, obtained from actual full periods. -/
theorem HyperbolicSurfaceModel.halfPlane_geodesicCut_eq_line_union
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C) :
    M.halfPlaneCover ⁻¹' ⋃₀ L =
      ⋃ l ∈ {l : HalfPlaneLine | l.carrier ⊆ M.halfPlaneCover ⁻¹' ⋃₀ L}, l.carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  apply subset_antisymm
  · intro u hu
    obtain ⟨C, hCL, huC⟩ := Set.mem_sUnion.mp hu
    obtain ⟨q, hq⟩ := hgeo C hCL
    obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
    have haxis := q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov
    have huq : M.halfPlaneCover u ∈ range q.curve := hq.symm ▸ huC
    rw [haxis] at huq
    obtain ⟨v, hv, hvu⟩ := huq
    obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v u).mp hvu
    let l := (hHyperbolicAxis A hA ht).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ g)
    have hl : l.carrier = (g • · : ℍ → ℍ) '' (hHyperbolicAxis A hA ht).carrier :=
      (hHyperbolicAxis A hA ht).realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ g)
    refine mem_iUnion₂.mpr ⟨l, ?_, ?_⟩
    · intro w hw
      rw [hl] at hw
      obtain ⟨v', hv', rfl⟩ := hw
      change M.halfPlaneCover (g • v') ∈ ⋃₀ L
      rw [(hΓ g).mp hg]
      refine Set.mem_sUnion.mpr ⟨C, hCL, ?_⟩
      rw [← hq, haxis]
      exact ⟨v', hv', rfl⟩
    · rw [hl]
      exact ⟨v, hv, hgv⟩
  · intro u hu
    obtain ⟨l, hl, hul⟩ := mem_iUnion₂.mp hu
    exact hl hul

/-- Actual components of the native complement of an arbitrary original
geodesic cut are convex chambers of its whole covering-line arrangement. -/
theorem HyperbolicSurfaceModel.halfPlane_geodesicCut_component_hConvex
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (z : M.halfPlaneCover ⁻¹' (⋃₀ L)ᶜ) :
    HConvex (connectedComponentIn (M.halfPlaneCover ⁻¹' (⋃₀ L)ᶜ) z.val) := by
  let W := {l : HalfPlaneLine | l.carrier ⊆ M.halfPlaneCover ⁻¹' ⋃₀ L}
  have hwall : (⋃ l ∈ W, l.carrier) = M.halfPlaneCover ⁻¹' ⋃₀ L :=
    (M.halfPlane_geodesicCut_eq_line_union L hgeo).symm
  have hV : M.halfPlaneCover ⁻¹' (⋃₀ L)ᶜ = (⋃ l ∈ W, l.carrier)ᶜ := by
    rw [preimage_compl, ← hwall]
  have hnot : z.val ∉ ⋃ l ∈ W, l.carrier := by
    rw [hwall]
    exact z.property
  have hconv := signatureCutWallChamber_hConvex W z.val hnot
  exact (congrArg (fun V : Set ℍ => connectedComponentIn V z.val) hV).symm ▸ hconv

/-- Every chosen lift of the same actual ambient complementary component
is convex. The component is retained before any pants recognition. -/
theorem HyperbolicSurfaceModel.halfPlane_geodesicComplement_component_hConvex
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (z : M.halfPlaneCover ⁻¹' P) :
    HConvex (connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val) := by
  obtain ⟨x, hx, rfl⟩ := hP
  let w : M.halfPlaneCover ⁻¹' (⋃₀ L)ᶜ :=
    ⟨z.val, connectedComponentIn_subset (⋃₀ L)ᶜ x z.property⟩
  rw [connectedComponentIn_preimage_connectedComponentIn M.halfPlaneCover
    M.halfPlaneCover_covering.continuous (⋃₀ L)ᶜ x z.val z.property]
  exact M.halfPlane_geodesicCut_component_hConvex L hgeo w

/-- The exact disk component used by the original chosen-lift extension
of the same ambient complementary piece is convex in the native disk metric. -/
theorem HyperbolicSurfaceModel.disc_geodesicComplement_component_convex
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (z : M.discCover ⁻¹' P) :
    DiscHConvex (discFiniteHomeomorph '' connectedComponentIn (M.discCover ⁻¹' P) z.val) := by
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let y : M.halfPlaneCover ⁻¹' P := ⟨E.symm z.val, by
    change M.discCover (E (E.symm z.val)) ∈ P
    rw [E.apply_symm_apply]
    exact z.property⟩
  have himage : E '' (M.halfPlaneCover ⁻¹' P) = M.discCover ⁻¹' P := by
    change E '' (E ⁻¹' (M.discCover ⁻¹' P)) = M.discCover ⁻¹' P
    exact E.image_preimage _
  have hcomponent : E '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) y.val =
      connectedComponentIn (M.discCover ⁻¹' P) z.val := by
    rw [E.image_connectedComponentIn y.property, himage]
    change connectedComponentIn (M.discCover ⁻¹' P) (E (E.symm z.val)) = _
    rw [E.apply_symm_apply]
  rw [← hcomponent]
  erw [image_image]
  have hmap : (fun w : ℍ => discFiniteHomeomorph (E w)) = halfPlaneToDisc := by
    funext w
    exact discFiniteHomeomorph.apply_symm_apply (halfPlaneToDisc w)
  rw [hmap]
  exact (hConvex_iff_cayley_discHConvex _).mp
    (M.halfPlane_geodesicComplement_component_hConvex L hgeo P hP y)

end LowDimensionalTopology.Geometry.Surfaces
