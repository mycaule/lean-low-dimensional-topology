/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealizationAssembly
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicProjectionUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerMarkedCuffs

/-! Original pants topology under an actual cuff-matching homeomorphism.
The compact intrinsic closure projects onto the whole ambient closure, so
the given intrinsic cuff copies cover exactly the actual ambient frontier.
Matching the actual global cuffs therefore transports the original open
pants type, with the specified target geodesics furnishing its boundary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A finite disjoint union of compact connected sets has precisely those
sets as its actual connected components. -/
theorem connectedComponentIn_sUnion_eq_of_finite_compact_disjoint
    {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (L : Set (Set Y)) (hfin : L.Finite) (hdis : L.Pairwise Disjoint)
    (hcompact : ∀ A ∈ L, IsCompact A) (hconn : ∀ A ∈ L, IsPreconnected A)
    {A : Set Y} (hA : A ∈ L) {x : Y} (hx : x ∈ A) :
    connectedComponentIn (⋃₀ L) x = A := by
  have hAsub : A ⊆ ⋃₀ L := subset_sUnion_of_mem hA
  have hxC : x ∈ connectedComponentIn (⋃₀ L) x := mem_connectedComponentIn (hAsub hx)
  apply subset_antisymm
  · intro y hy
    by_contra hyA
    let B := ⋃₀ (L \ {A})
    have hBclosed : IsClosed B :=
      (hfin.sdiff.isCompact_sUnion (fun T hT => hcompact T hT.1)).isClosed
    have hAB : Disjoint A B := by
      apply disjoint_left.mpr
      rintro z hzA ⟨T, hT, hzT⟩
      exact disjoint_left.mp (hdis hA hT.1
        (fun he => hT.2 (by simpa only [mem_singleton_iff] using he.symm))) hzA hzT
    have hsub : connectedComponentIn (⋃₀ L) x ⊆ A ∪ B := by
      intro z hz
      obtain ⟨T, hT, hzT⟩ := connectedComponentIn_subset (⋃₀ L) x hz
      by_cases he : T = A
      · exact Or.inl (he ▸ hzT)
      · exact Or.inr ⟨T, ⟨hT, by simpa only [mem_singleton_iff] using he⟩, hzT⟩
    have hyB : y ∈ B := (hsub hy).resolve_left hyA
    obtain ⟨z, _hzC, hzAB⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
      A B (hcompact A hA).isClosed hBclosed hsub ⟨x, hxC, hx⟩ ⟨y, hy, hyB⟩
    exact disjoint_left.mp hAB hzAB.1 hzAB.2
  · exact (hconn A hA).subset_connectedComponentIn hx hAsub

/-- A homeomorphism preserves the book's open pants type when its actual
frontier is the finite disjoint family of specified target geodesics. -/
theorem IsHyperbolicPairOfPants.map_homeomorph_of_frontier_family
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (N : HyperbolicSurfaceModel S.toRiemannSurface)
    {P : Set X} (hP : IsHyperbolicPairOfPants M P) (E : X ≃ₜ Y)
    (L : Set (Set Y)) (hfin : L.Finite) (hgeo : IsSimpleGeodesicFamily N L)
    (hfront : frontier (E '' P) = ⋃₀ L) :
    IsHyperbolicPairOfPants N (E '' P) := by
  let := S.t2Space
  have hcompact (A : Set Y) (hA : A ∈ L) : IsCompact A := by
    obtain ⟨q, _hq, hqtrace⟩ := hgeo.1 A hA
    exact hqtrace ▸ q.isCompact_trace
  have hconn (A : Set Y) (hA : A ∈ L) : IsPreconnected A := by
    obtain ⟨q, _hq, hqtrace⟩ := hgeo.1 A hA
    exact hqtrace ▸ isPreconnected_range q.continuous
  refine ⟨E.isOpenMap P hP.1, ?_, ?_, ?_⟩
  · rw [← E.image_closure]
    exact hP.2.1.image E.continuous
  · exact ⟨(E.image P).symm.trans hP.2.2.1.some⟩
  · intro y hy
    obtain ⟨A, hA, hyA⟩ := hfront ▸ hy
    obtain ⟨q, hq, hqtrace⟩ := hgeo.1 A hA
    refine ⟨q, hq, ?_⟩
    rw [hfront, connectedComponentIn_sUnion_eq_of_finite_compact_disjoint
      L hfin hgeo.2 hcompact hconn hA hyA]
    exact hqtrace

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {P : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}

/-- The specified original projection maps the entire actual open kernel
onto the original pants. -/
theorem OriginalFNIntrinsicPants.projection_kernel_image
    (D : OriginalFNIntrinsicPants M P global) : D.projection '' D.kernel = P := by
  have hp : (D.projection : D.Extension → X) = pantsNielsenExtensionProjection M P D.seed :=
    funext D.projection_eq_canonical
  rw [hp]
  exact pantsNielsenExtensionProjection_kernel_image M P D.seed D.pants

/-- Compactness of the actual intrinsic closure makes its original
projection cover the whole ambient closure, including identified copies. -/
theorem OriginalFNIntrinsicPants.projection_closure_kernel_image
    (D : OriginalFNIntrinsicPants M P global) :
    D.projection '' closure D.kernel = closure P := by
  let := R.t2Space
  have hc := D.compact_kernel.image D.projection.continuous
  apply subset_antisymm
  · have h := image_closure_subset_closure_image D.projection.continuous (s := D.kernel)
    rwa [D.projection_kernel_image] at h
  · apply closure_minimal _ hc.isClosed
    intro y hy
    have hyim : y ∈ D.projection '' D.kernel := D.projection_kernel_image.symm ▸ hy
    exact image_mono subset_closure hyim

/-- The original projection covers exactly the actual ambient frontier;
the statement retains all intrinsic copies and permits coincident images. -/
theorem OriginalFNIntrinsicPants.projection_frontier_kernel_image
    (D : OriginalFNIntrinsicPants M P global) :
    D.projection '' frontier D.kernel = frontier P := by
  apply subset_antisymm
  · have hp : (D.projection : D.Extension → X) = pantsNielsenExtensionProjection M P D.seed :=
      funext D.projection_eq_canonical
    rw [hp]
    exact pantsNielsenExtensionProjection_frontier_subset M P D.seed D.pants
  · intro y hy
    have hycl := frontier_subset_closure hy
    rw [← D.projection_closure_kernel_image] at hycl
    obtain ⟨x, hxcl, hxy⟩ := hycl
    have hxn : x ∉ D.kernel := by
      intro hx
      have hyP : y ∈ P := D.projection_kernel_image ▸ ⟨x, hx, hxy⟩
      exact (D.pants.1.frontier_eq ▸ hy).2 hyP
    refine ⟨x, ?_, hxy⟩
    rw [(isOpen_pantsNielsenKernel _ _ _ D.pants).frontier_eq]
    exact ⟨hxcl, hxn⟩

/-- Each prescribed full intrinsic cuff projects onto exactly its given
global cuff trace, by the actual cuff homeomorphism in the original record. -/
theorem OriginalFNIntrinsicPants.projection_cuff_image
    (D : OriginalFNIntrinsicPants M P global) (i : Fin 3) :
    D.projection '' range (D.cuff i).curve = range (global i).curve := by
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact D.cuffMap_val i ⟨x, hx⟩ ▸ (D.cuffMap i ⟨x, hx⟩).property
  · intro y hy
    let x := (D.cuffMap i).symm ⟨y, hy⟩
    refine ⟨x.val, x.property, ?_⟩
    exact (D.cuffMap_val i x).symm.trans (congrArg Subtype.val ((D.cuffMap i).apply_symm_apply ⟨y, hy⟩))

/-- The given three intrinsic copies cover exactly the actual ambient
frontier. Distinct copies may project to the same global cuff. -/
theorem OriginalFNIntrinsicPants.frontier_eq_iUnion_global_cuff
    (D : OriginalFNIntrinsicPants M P global) :
    frontier P = ⋃ i : Fin 3, range (global i).curve := by
  rw [← D.projection_frontier_kernel_image, D.frontier_eq_iUnion_cuff, image_iUnion]
  exact iUnion_congr D.projection_cuff_image

/-- A specified cuff-matching homeomorphism sends every original reference
pants component to an actual target hyperbolic pair of pants. Only the
already specified target geodesics and original topological map are used. -/
theorem OriginalFNRealization.pants_image_isHyperbolicPairOfPants
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (m : MarkedRiemannSurface.{0, 0} R)
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic N) (f : X ≃ₜ m.carrier)
    (hqsimple : ∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → m.carrier))
    (hqfamily : IsSimpleGeodesicFamily N (range (fun j => range (q j).curve)))
    (himage : ∀ j, f '' range (D₀.cuff j).curve = range (q j).curve)
    (a : Fin (2 * g - 2)) :
    IsHyperbolicPairOfPants N (f '' (D₀.component a).val) := by
  let L := range (fun i : Fin 3 => range (q (inc.copy.symm (a, i)).1).curve)
  have hsub : L ⊆ range (fun j => range (q j).curve) := by
    rintro _ ⟨i, rfl⟩
    exact mem_range_self _
  have hlocal : IsSimpleGeodesicFamily N L := by
    refine ⟨?_, ?_⟩
    · rintro A ⟨i, rfl⟩
      exact ⟨q _, hqsimple _, rfl⟩
    · intro A hA B hB hne
      exact hqfamily.2 (hsub hA) (hsub hB) hne
  apply (D₀.pants a).pants.map_homeomorph_of_frontier_family N f L (finite_range _) hlocal
  rw [← f.image_frontier, (D₀.pants a).frontier_eq_iUnion_global_cuff, image_iUnion]
  simp only [himage, L, sUnion_range]

end LowDimensionalTopology.Geometry.Teichmuller
