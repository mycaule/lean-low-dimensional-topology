/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCuffProjectionHomeomorph
public import LowDimensionalTopology.External.TauCeti.Topology.ConnectedComponents

/-!
# Every entire intrinsic completed cuff projects to one whole original cuff

The topological cuff components of the literal Hubbard cut correspond to the
actual complete frontier components of its unchanged kernel. The original
projection restricts to a homeomorphism from each such whole cuff onto a
member of the given original geodesic family. The result concerns the given
completion's point map and all its intrinsic cuffs, before pants recognition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius
open LowDimensionalTopology.Unproved.Teichmuller

/-- Every genuine completion uses the same literal original projection at
every point, since the actual closed-lift projection is surjective. -/
theorem HubbardCutCompletion.projection_eq_original
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) : W.projection = hubbardCutOriginalProjection M P s := by
  ext a
  obtain ⟨u, rfl⟩ := hubbardCutProjection_surjective M P s a
  rw [W.projection_lift, hubbardCutOriginalProjection_lift]

/-- Every actual topological cuff of the literal completed finite cut maps
onto one whole prescribed original cuff by a genuine homeomorphism, whose
underlying point map is the original completion projection. -/
theorem HyperbolicSurfaceModel.finiteCut_cuff_projection_homeomorph
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s)
    (C : Set (HubbardCut M P s)) (hC : C ∈ GraphMinor.Surface.cuffs (HubbardCut M P s)) :
    ∃ (T : Set X) (_hT : T ∈ L) (e : C ≃ₜ T),
      ∀ x : C, (e x).val = W.projection x.val := by
  classical
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  let F : HubbardCut M P s → PantsNielsenExtension M P s :=
    fun a => (hubbardCutClosedKernelHomeomorph M P s a).val
  have hproj (a : HubbardCut M P s) :
      pantsNielsenExtensionProjection M P s (F a) = W.projection a := by
    obtain ⟨u, rfl⟩ := hubbardCutProjection_surjective M P s a
    dsimp only [F]
    rw [hubbardCutClosedKernelHomeomorph_projection,
      pantsNielsenExtensionProjection_discCover, W.projection_lift]
  have hFi : IsEmbedding F := IsEmbedding.subtypeVal.comp (hubbardCutClosedKernelHomeomorph M P s).isEmbedding
  have hgeo' : ∀ T ∈ L, ∃ r : OriginalClosedGeodesic M, range r.curve = T := by
    intro T hT
    obtain ⟨r, _hr, htrace⟩ := hgeo T hT
    exact ⟨r, htrace⟩
  have hbd := M.geodesicComplementCut_boundary_eq L hL hgeo' P hP s W
  have hbdimage : F '' GraphMinor.Surface.bd (HubbardCut M P s) = frontier K := by
    rw [hbd]
    exact M.geodesicComplementCut_boundary_image_kernel L hL hgeo P hP s W
  have hpre : F ⁻¹' frontier K = GraphMinor.Surface.bd (HubbardCut M P s) := by
    rw [← hbdimage, preimage_image_eq _ hFi.injective]
  obtain ⟨a, ha, haC⟩ := hC
  have haF : F a ∈ frontier K := hbdimage ▸ mem_image_of_mem F ha
  obtain ⟨n, q, hsimple, _hinj, hpair, hfront⟩ := M.finiteCut_kernel_simple_geodesic_census
    L hL hdis hgeo P hP s W
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hfront.symm ▸ haF)
  have hcomp : connectedComponentIn (frontier K) (F a) = range (q i).curve := by
    rw [← hfront]
    exact Auxiliary.Topology.connectedComponentIn_iUnion_finite_disjoint_closed
      (fun j => range (q j).curve) (fun j => (q j).isCompact_trace.isClosed)
      (fun j => isPreconnected_range (q j).continuous) hpair i _ hi
  have hFC : F '' C = range (q i).curve := by
    rw [← haC, ← hpre]
    apply (hFi.isInducing.image_connectedComponentIn_preimage ?_).trans hcomp
    intro y hy
    have hyF : y ∈ frontier K := connectedComponentIn_subset _ _ hy
    obtain ⟨b, _hb, hby⟩ := hbdimage.symm ▸ hyF
    exact ⟨b, hby⟩
  let eC : C ≃ₜ range (q i).curve :=
    (hFi.homeomorphImage C).trans (Homeomorph.setCongr hFC)
  obtain ⟨r, eR, _hr, hrL, _hlen, heR⟩ :=
    (q i).exists_original_cut_cuff_projection_homeomorph M L hL hdis hgeo P hP s
      (hsimple i) (fun _ hx => hfront ▸ mem_iUnion.mpr ⟨i, hx⟩)
  refine ⟨range r.curve, hrL, eC.trans eR, ?_⟩
  intro x
  change (eR (eC x)).val = W.projection x.val
  rw [heR]
  have heC : (eC x).val = F x.val := by
    simp [eC, IsEmbedding.homeomorphImage, Homeomorph.setCongr]
  rw [heC]
  exact hproj x.val

/-- Specialization to a piece with compact closure. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_cuff_projection_homeomorph
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (_hcompact : IsCompact (closure P)) (W : HubbardCutCompletion M P s)
    (C : Set (HubbardCut M P s)) (hC : C ∈ GraphMinor.Surface.cuffs (HubbardCut M P s)) :
    ∃ (T : Set X) (_hT : T ∈ L) (e : C ≃ₜ T),
      ∀ x : C, (e x).val = W.projection x.val :=
  M.finiteCut_cuff_projection_homeomorph L hL hdis hgeo P hP s W C hC

/-- The image of every actual completed cuff is one member of the original
cut, and the original projection is injective on that entire intrinsic cuff. -/
theorem HyperbolicSurfaceModel.finiteCut_cuff_projection_bijOn
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s)
    (C : Set (HubbardCut M P s)) (hC : C ∈ GraphMinor.Surface.cuffs (HubbardCut M P s)) :
    W.projection '' C ∈ L ∧ InjOn W.projection C := by
  obtain ⟨T, hTL, e, he⟩ := M.finiteCut_cuff_projection_homeomorph
    L hL hdis hgeo P hP s W C hC
  have him : W.projection '' C = T := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (he ⟨x, hx⟩) ▸ (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).property, ?_⟩
      exact (he (e.symm ⟨y, hy⟩)).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  refine ⟨him ▸ hTL, ?_⟩
  intro x hx y hy hxy
  apply congrArg Subtype.val (e.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) ?_)
  apply Subtype.ext
  rw [he, he, hxy]

/-- Specialization to a piece with compact closure. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_cuff_projection_bijOn
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (_hcompact : IsCompact (closure P)) (W : HubbardCutCompletion M P s)
    (C : Set (HubbardCut M P s)) (hC : C ∈ GraphMinor.Surface.cuffs (HubbardCut M P s)) :
    W.projection '' C ∈ L ∧ InjOn W.projection C :=
  M.finiteCut_cuff_projection_bijOn L hL hdis hgeo P hP s W C hC

end LowDimensionalTopology.Geometry.Surfaces
