/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutEssentialCircles
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutFrontierCensus
public import LowDimensionalTopology.Geometry.Surfaces.CompactBoundaryCuffs

/-! Only the cuff locus needs to be compact when the interior has cusps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)

include hL hdis hgeo hP

/-- In a finite simple cut the full retained boundary of an individual piece is
compact, even when the original piece has infinite ends. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_boundary_isCompact
    (W : HubbardCutCompletion M P s) : IsCompact (range W.inclusion)ᶜ := by
  classical
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  obtain ⟨ho, hc⟩ := M.geodesicComplement_open_pathConnected L hL hgeo' P hP
  have hf : IsCompact (frontier P) := by
    have hU : IsCompact (⋃₀ L) := hL.isCompact_sUnion (by
      intro C hC
      obtain ⟨q, rfl⟩ := hgeo' C hC
      exact q.isCompact_trace)
    exact hU.of_isClosed_subset isClosed_frontier
      (M.geodesicComplement_frontier_subset_cut L hL hgeo' P hP)
  let e := hubbardCutClosedKernelHomeomorph M P s
  let f := Subtype.val ∘ e
  have he : IsClosedEmbedding f := isClosed_closure.isClosedEmbedding_subtypeVal.comp
    e.isClosedEmbedding
  have hvalue (p : P) : f (W.inclusion p) = (openLiftKernelHomeomorph M P s ho hc p).val := by
    apply HubbardCutCompletion.projection_kernel_injOn M P s W
    · exact (HubbardCutCompletion.mem_inclusion_range_iff_kernel M P s W _).mp ⟨p, rfl⟩
    · exact (openLiftKernelHomeomorph M P s ho hc p).property
    · rw [openLiftKernelHomeomorph_original_projection]
      exact (HubbardCutCompletion.projection_eq_extension_projection M P s W _).symm.trans
        (W.projection_inclusion p)
  choose O K hO hxO hK hcontain using fun x : frontier P =>
    M.geodesicComplement_locally_compact_kernel_image P s L hL hdis hgeo hP ho hc
      x.val (frontier_subset_closure x.property)
  obtain ⟨t, ht⟩ := hf.elim_finite_subcover O hO (fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩)
  have hK' : IsCompact (⋃ x ∈ t, K x) := t.isCompact_biUnion (fun x _ => hK x)
  apply (he.isCompact_preimage hK').of_isClosed_subset W.inclusion_open.isOpen_range.isClosed_compl
  intro a ha
  have hpa : W.projection a ∈ frontier P := by
    rw [← M.geodesicComplementCut_boundary_projection L hL hdis hgeo P hP s W]
    exact ⟨a, ha, rfl⟩
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (ht hpa)
  apply mem_iUnion₂.mpr
  refine ⟨x, hx, ?_⟩
  by_contra h
  let U := (W.projection ⁻¹' O x) ∩ (f ⁻¹' (K x)ᶜ)
  have hU : IsOpen U := (hO x |>.preimage W.projection.continuous).inter
    ((hK x).isClosed.isOpen_compl.preimage he.continuous)
  obtain ⟨_, ⟨hp, hn⟩, p, rfl⟩ := mem_closure_iff.mp (W.inclusion_dense a) U hU ⟨hpx, h⟩
  apply hn
  rw [hvalue]
  exact hcontain x p ((W.projection_inclusion p) ▸ (show W.projection (W.inclusion p) ∈ O x from hp))

omit hL hdis hgeo hP in
/-- All intrinsic cuffs, allowing noncompact interiors. -/
theorem HyperbolicSurfaceModel.finiteCut_boundary_circle_census
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) :
    ∃ (n : ℕ) (c : Fin n → C(Circle, HubbardCut M P s)),
      (∀ i, Function.Injective (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (⋃ i, range (c i)) = (range W.inclusion)ᶜ ∧
      range (fun i => range (c i)) = GraphMinor.Surface.cuffs (HubbardCut M P s) ∧
      (⋃ i, W.projection '' range (c i)) = frontier P := by
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  let := (hubbardCutClosedKernelHomeomorph M P s).isEmbedding.t2Space
  let := M.geodesicComplementCut_chartedSpace L hL hdis hgeo P hP s
  have hb : IsCompact (GraphMinor.Surface.bd (HubbardCut M P s)) := by
    rw [M.geodesicComplementCut_boundary_eq L hL (fun C hC => by
      obtain ⟨q, _, h⟩ := hgeo C hC
      exact ⟨q, h⟩) P hP s W]
    exact M.geodesicComplementCut_boundary_isCompact L hL hdis hgeo P hP s W
  obtain ⟨n, c, hinj, hpair, hbd, hcuffs⟩ :=
    exists_intrinsic_boundary_circle_census_of_cuffs (cuffs_of_compact_boundary _ hb)
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  rw [M.geodesicComplementCut_boundary_eq L hL hgeo' P hP s W] at hbd
  refine ⟨n, c, hinj, hpair, hbd, hcuffs, ?_⟩
  rw [← image_iUnion, hbd]
  exact M.geodesicComplementCut_boundary_projection L hL hdis hgeo P hP s W

end LowDimensionalTopology.Geometry.Surfaces
