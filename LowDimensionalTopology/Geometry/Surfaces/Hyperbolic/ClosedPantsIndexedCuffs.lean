/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCuffPairing

/-!
# Indexed complete intrinsic cuffs and the actual global two-copy incidence

A complete intrinsic frontier-component census on every actual original cut
piece gives an enumeration of all literal completed cuffs. The actual
projection assigns every such index to its global cutting geodesic, and every
global cuff has exactly two indices. The resulting incidence equivalence
keeps both copies when they lie in the same piece.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)

/-- All literal intrinsic cuffs correspond to all actual components of
the entire intrinsic kernel frontier, by the genuine closed-kernel embedding. -/
def HyperbolicSurfaceModel.geodesicComplementCutCuffKernelEquiv
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) :
    {C : Set (HubbardCut M P s) // C ∈ GraphMinor.Surface.cuffs (HubbardCut M P s)} ≃
      {T : Set (PantsNielsenExtension M P s) //
        ∃ x ∈ frontier (pantsNielsenKernel M P s),
          connectedComponentIn (frontier (pantsNielsenKernel M P s)) x = T} := by
  let F (a : HubbardCut M P s) := (hubbardCutClosedKernelHomeomorph M P s a).val
  have hFi : IsEmbedding F := IsEmbedding.subtypeVal.comp (hubbardCutClosedKernelHomeomorph M P s).isEmbedding
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  have him : F '' GraphMinor.Surface.bd (HubbardCut M P s) = frontier (pantsNielsenKernel M P s) := by
    rw [M.geodesicComplementCut_boundary_eq L hL hgeo' P hP s W]
    exact M.geodesicComplementCut_boundary_image_kernel L hL hgeo P hP s W
  have hpre : F ⁻¹' frontier (pantsNielsenKernel M P s) = GraphMinor.Surface.bd (HubbardCut M P s) := by
    rw [← him, preimage_image_eq _ hFi.injective]
  have hcc (a : HubbardCut M P s) :
      F '' connectedComponentIn (GraphMinor.Surface.bd (HubbardCut M P s)) a =
        connectedComponentIn (frontier (pantsNielsenKernel M P s)) (F a) := by
    rw [← hpre]
    apply hFi.isInducing.image_connectedComponentIn_preimage
    intro z hz
    obtain ⟨b, _hb, hbz⟩ := him.symm ▸ connectedComponentIn_subset _ _ hz
    exact ⟨b, hbz⟩
  let f (C : {C : Set (HubbardCut M P s) // C ∈ GraphMinor.Surface.cuffs (HubbardCut M P s)}) :
      {T : Set (PantsNielsenExtension M P s) //
        ∃ x ∈ frontier (pantsNielsenKernel M P s),
          connectedComponentIn (frontier (pantsNielsenKernel M P s)) x = T} :=
    ⟨F '' C.val, by
      obtain ⟨a, ha, haC⟩ := C.property
      exact ⟨F a, him ▸ mem_image_of_mem F ha, (hcc a).symm.trans (congrArg (Set.image F) haC)⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro C D hCD
    exact Subtype.ext (hFi.injective.image_injective (congrArg Subtype.val hCD))
  · rintro ⟨T, x, hx, hxT⟩
    obtain ⟨a, ha, hax⟩ := him.symm ▸ hx
    refine ⟨⟨connectedComponentIn (GraphMinor.Surface.bd (HubbardCut M P s)) a, a, ha, rfl⟩,
      Subtype.ext ?_⟩
    exact (hcc a).trans ((congrArg (connectedComponentIn (frontier (pantsNielsenKernel M P s))) hax).trans hxT)

/-- The cuff-kernel equivalence uses exactly the actual embedding's image
of the whole intrinsic cuff. -/
theorem HyperbolicSurfaceModel.geodesicComplementCutCuffKernelEquiv_image
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s)
    (C : {C : Set (HubbardCut M P s) // C ∈ GraphMinor.Surface.cuffs (HubbardCut M P s)}) :
    (M.geodesicComplementCutCuffKernelEquiv L hL hgeo P hP s W C).val =
      (fun a : HubbardCut M P s => (hubbardCutClosedKernelHomeomorph M P s a).val) '' C.val := rfl

/-- A given distinct complete three-geodesic frontier-component census
enumerates all actual literal intrinsic cuffs, without losing either side. -/
def HyperbolicSurfaceModel.geodesicComplementIndexedCuffsEquiv
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s)
    (q : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M P s))
    (hq : Function.Injective (fun i => range (q i).curve))
    (hcensus : range (fun i => range (q i).curve) =
      {T : Set (PantsNielsenExtension M P s) | ∃ x ∈ frontier (pantsNielsenKernel M P s),
        connectedComponentIn (frontier (pantsNielsenKernel M P s)) x = T}) :
    Fin 3 ≃ {C : Set (HubbardCut M P s) // C ∈ GraphMinor.Surface.cuffs (HubbardCut M P s)} := by
  let f (i : Fin 3) : {T : Set (PantsNielsenExtension M P s) //
      ∃ x ∈ frontier (pantsNielsenKernel M P s),
        connectedComponentIn (frontier (pantsNielsenKernel M P s)) x = T} :=
    ⟨range (q i).curve, by
      change range (q i).curve ∈ {T | ∃ x ∈ frontier (pantsNielsenKernel M P s),
        connectedComponentIn (frontier (pantsNielsenKernel M P s)) x = T}
      rw [← hcensus]
      exact mem_range_self i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact hq (congrArg Subtype.val h)
    · intro T
      have hT : T.val ∈ range (fun i => range (q i).curve) := by
        rw [hcensus]
        exact T.property
      obtain ⟨i, hi⟩ := hT
      exact ⟨i, Subtype.ext hi⟩
  exact (Equiv.ofBijective f hf).trans
    (M.geodesicComplementCutCuffKernelEquiv L hL hgeo P hP s W).symm

/-- The whole intrinsic cuff attached to an index has precisely the
specified original intrinsic geodesic trace as its kernel image. -/
theorem HyperbolicSurfaceModel.geodesicComplementIndexedCuffsEquiv_image
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s)
    (q : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M P s))
    (hq : Function.Injective (fun i => range (q i).curve))
    (hcensus : range (fun i => range (q i).curve) =
      {T : Set (PantsNielsenExtension M P s) | ∃ x ∈ frontier (pantsNielsenKernel M P s),
        connectedComponentIn (frontier (pantsNielsenKernel M P s)) x = T}) (i : Fin 3) :
    (fun a : HubbardCut M P s => (hubbardCutClosedKernelHomeomorph M P s a).val) ''
      (M.geodesicComplementIndexedCuffsEquiv L hL hgeo P hP s W q hq hcensus i).val =
        range (q i).curve := by
  let E := M.geodesicComplementCutCuffKernelEquiv L hL hgeo P hP s W
  have he := congrArg Subtype.val (E.apply_symm_apply
    ⟨range (q i).curve, by
      change range (q i).curve ∈ {T | ∃ x ∈ frontier (pantsNielsenKernel M P s),
        connectedComponentIn (frontier (pantsNielsenKernel M P s)) x = T}
      rw [← hcensus]
      exact mem_range_self i⟩)
  exact he

/-- The original projection of the entire actual literal cuff is exactly
the original projection of the prescribed entire intrinsic geodesic trace. -/
theorem HyperbolicSurfaceModel.geodesicComplementIndexedCuffsEquiv_projection_image
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s)
    (q : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M P s))
    (hq : Function.Injective (fun i => range (q i).curve))
    (hcensus : range (fun i => range (q i).curve) =
      {T : Set (PantsNielsenExtension M P s) | ∃ x ∈ frontier (pantsNielsenKernel M P s),
        connectedComponentIn (frontier (pantsNielsenKernel M P s)) x = T}) (i : Fin 3) :
    W.projection '' (M.geodesicComplementIndexedCuffsEquiv L hL hgeo P hP s W q hq hcensus i).val =
      pantsNielsenExtensionProjection M P s '' range (q i).curve := by
  rw [← M.geodesicComplementIndexedCuffsEquiv_image L hL hgeo P hP s W q hq hcensus i,
    image_image]
  apply image_congr
  intro a _ha
  exact HubbardCutCompletion.projection_eq_kernelProjection M P s W a

end LowDimensionalTopology.Geometry.Surfaces
