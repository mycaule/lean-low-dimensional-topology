/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsIsometricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicPantsDecomposition

/-! Actual native covering isometries transport complete original
geodesic decomposing systems. The associated complement components are
the actual homeomorphic images, including all of them, rather than a
separately chosen pants family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}

/-- The actual image family retains all original simple geodesic
witnesses and pairwise disjointness through a native covering isometry. -/
theorem IsSimpleGeodesicFamily.map_covering_isometry
    {L : Set (Set X)} (hL : IsSimpleGeodesicFamily M L)
    (e : X ≃ₜ Y) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u, N.halfPlaneCover (ι u) = e (M.halfPlaneCover u)) :
    IsSimpleGeodesicFamily N ((fun C : Set X => e '' C) '' L) := by
  refine ⟨?_, ?_⟩
  · rintro C ⟨B, hB, rfl⟩
    obtain ⟨q, hq, htrace⟩ := hL.1 B hB
    obtain ⟨r, hr, _hpoint, hrange, _hlen⟩ :=
      q.exists_simple_image_of_covering_isometry hq e ι hcover
    exact ⟨r, hr, hrange.trans (congrArg (fun A => e '' A) htrace)⟩
  · rintro C ⟨A, hA, rfl⟩ D ⟨B, hB, rfl⟩ hne
    have hAB : A ≠ B := fun h => hne (congrArg (fun V => e '' V) h)
    apply Set.disjoint_left.mpr
    rintro y ⟨a, ha, hay⟩ ⟨b, hb, hby⟩
    have hab : a = b := e.injective (hay.trans hby.symm)
    subst b
    exact Set.disjoint_left.mp (hL.2 hA hB hAB) ha hb

/-- Inclusion maximality of the full original geodesic family is
preserved, using the actual inverse covering isometry for every candidate. -/
theorem IsGeodesicDecomposingSystem.map_covering_isometry
    {L : Set (Set X)} (hL : IsGeodesicDecomposingSystem M L)
    (e : X ≃ₜ Y) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u, N.halfPlaneCover (ι u) = e (M.halfPlaneCover u)) :
    IsGeodesicDecomposingSystem N ((fun C : Set X => e '' C) '' L) := by
  have hinv (u : ℍ) : M.halfPlaneCover (ι.symm u) = e.symm (N.halfPlaneCover u) := by
    apply e.injective
    rw [← hcover, ι.apply_symm_apply, e.apply_symm_apply]
  refine ⟨hL.1.map_covering_isometry e ι hcover, ?_⟩
  intro K hK hLK
  have hKinv := hK.map_covering_isometry e.symm ι.symm hinv
  have hsub : L ⊆ (fun C : Set Y => e.symm '' C) '' K := by
    intro C hC
    refine ⟨e '' C, hLK (mem_image_of_mem (fun V : Set X => e '' V) hC), ?_⟩
    change e.symm '' (e '' C) = C
    rw [image_image]
    simp only [e.symm_apply_apply, image_id']
  have hKeq := hL.eq_of_subset hKinv hsub
  intro C hC
  have hCin : e.symm '' C ∈ L :=
    hKeq ▸ mem_image_of_mem (fun V : Set Y => e.symm '' V) hC
  refine ⟨e.symm '' C, hCin, ?_⟩
  change e '' (e.symm '' C) = C
  rw [image_image]
  simp only [e.apply_symm_apply, image_id']

/-- A homeomorphism gives the complete actual complement-component
equivalence for a curve family and its image. No pants classification or
choice of component enumeration is assumed. -/
def geodesicComplementComponents.imageEquiv
    (e : X ≃ₜ Y) (L : Set (Set X)) :
    {C : Set X // C ∈ geodesicComplementComponents L} ≃
      {C : Set Y // C ∈ geodesicComplementComponents ((fun V : Set X => e '' V) '' L)} := by
  have hcompl : e '' (⋃₀ L)ᶜ = (⋃₀ ((fun V : Set X => e '' V) '' L))ᶜ := by
    rw [e.image_compl, image_sUnion]
  let f (C : {C : Set X // C ∈ geodesicComplementComponents L}) :
      {C : Set Y // C ∈ geodesicComplementComponents ((fun V : Set X => e '' V) '' L)} :=
    ⟨e '' C.val, by
      obtain ⟨x, hx, hCx⟩ := C.property
      refine ⟨e x, hcompl ▸ mem_image_of_mem e hx, ?_⟩
      rw [← hCx, e.image_connectedComponentIn hx, hcompl]⟩
  apply Equiv.ofBijective f
  constructor
  · intro A B h
    apply Subtype.ext
    exact e.injective.image_injective (congrArg Subtype.val h)
  · intro B
    obtain ⟨y, hy, hBy⟩ := B.property
    have hx : e.symm y ∈ (⋃₀ L)ᶜ := by
      apply e.injective.mem_set_image.mp
      rw [e.apply_symm_apply, hcompl]
      exact hy
    let A : {C : Set X // C ∈ geodesicComplementComponents L} :=
      ⟨connectedComponentIn (⋃₀ L)ᶜ (e.symm y), e.symm y, hx, rfl⟩
    refine ⟨A, Subtype.ext ?_⟩
    change e '' connectedComponentIn (⋃₀ L)ᶜ (e.symm y) = B.val
    rw [e.image_connectedComponentIn hx, hcompl, e.apply_symm_apply]
    exact hBy

end LowDimensionalTopology.Geometry.Surfaces
