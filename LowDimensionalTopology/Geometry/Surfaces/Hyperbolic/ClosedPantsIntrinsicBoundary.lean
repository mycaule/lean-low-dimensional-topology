/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedRegionTopologicalBoundary
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutClassification
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutBoundary

/-!
# The entire intrinsic boundary of an actual completed geodesic cut

The surface-classification boundary is precisely the complement of the
unchanged original interior in the literal Hubbard completion. Its finite
cuffs therefore enumerate actual retained cut sides. Distinct intrinsic cuffs
are kept distinct even when the original projection has the same image.

These conclusions precede pants recognition and apply to every finite simple
geodesic cut with compact component closure. No genus or three-cuff premise is
used. The final projection statement covers the whole original frontier.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius
open LowDimensionalTopology.Unproved.Teichmuller

/-- The actual open kernel of a finite original geodesic cut is regular
open in its unchanged exact-stabilizer extension. -/
theorem HyperbolicSurfaceModel.geodesicComplement_kernel_regular
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    interior (closure (pantsNielsenKernel M P s)) = pantsNielsenKernel M P s := by
  let N := pantsNielsenExtensionModel M P s
  apply N.halfPlaneCover_surjective.preimage_injective
  rw [N.halfPlaneCover_covering.isOpenMap.preimage_interior_eq_interior_preimage
    N.halfPlaneCover_covering.continuous,
    N.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      N.halfPlaneCover_covering.continuous]
  exact M.geodesicComplement_nativeKernel_regular L hL hgeo P hP s

/-- Membership in the unchanged original interior is detected in the
literal closed-kernel realization, for every genuine Hubbard completion. -/
theorem HubbardCutCompletion.mem_inclusion_range_iff_kernel
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) (a : HubbardCut M P s) :
    a ∈ range W.inclusion ↔
      (hubbardCutClosedKernelHomeomorph M P s a).val ∈ pantsNielsenKernel M P s := by
  obtain ⟨u, rfl⟩ := hubbardCutProjection_surjective M P s a
  rw [W.inclusion_range, hubbardCutProjection_mem_open_range_iff,
    hubbardCutClosedKernelHomeomorph_projection]
  change u.val ∈ connectedComponentIn (M.discCover ⁻¹' P) s.val ↔
    u.val ∈ (pantsNielsenExtensionModel M P s).discCover ⁻¹' pantsNielsenKernel M P s
  rw [pantsNielsenExtensionModel_preimage_kernel]

/-- The intrinsic topological boundary is the entire retained boundary of
the same original-length completion. It is independent of its presentation. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_boundary_eq
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) :
    GraphMinor.Surface.bd (HubbardCut M P s) = (range W.inclusion)ᶜ := by
  let := (pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas.toChartedSpace
  ext a
  change ¬ GraphMinor.Surface.IsInteriorPoint a ↔ a ∉ range W.inclusion
  rw [← GraphMinor.Surface.isInteriorPoint_homeomorph_iff
    (hubbardCutClosedKernelHomeomorph M P s) a,
    complexChartedSpace_isInteriorPoint_subtype_iff,
    M.geodesicComplement_kernel_regular L hL hgeo P hP s,
    HubbardCutCompletion.mem_inclusion_range_iff_kernel M P s W a]

/-- Finite circular boundary components give an enumeration by embeddings. -/
theorem exists_intrinsic_boundary_circle_census_of_cuffs
    {Y : Type*} [TopologicalSpace Y] (hY : (GraphMinor.Surface.cuffs Y).Finite ∧
      ∀ C ∈ GraphMinor.Surface.cuffs Y, GraphMinor.Surface.IsOArc C) :
    ∃ (n : ℕ) (c : Fin n → C(Circle, Y)),
      (∀ i, Function.Injective (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (⋃ i, range (c i)) = GraphMinor.Surface.bd Y ∧
      range (fun i => range (c i)) = GraphMinor.Surface.cuffs Y := by
  classical
  have hfin := hY.1
  let ι := {C : Set Y // C ∈ GraphMinor.Surface.cuffs Y}
  let : Fintype ι := hfin.fintype
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let d (i : Fin (Fintype.card ι)) : Circle ≃ₜ (e i).val :=
    (hY.2 (e i).val (e i).property).some
  let c (i : Fin (Fintype.card ι)) : C(Circle, Y) :=
    ⟨fun z => (d i z).val, continuous_subtype_val.comp (d i).continuous⟩
  have htrace (i : Fin (Fintype.card ι)) : range (c i) = (e i).val := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (d i z).property
    · intro hy
      exact ⟨(d i).symm ⟨y, hy⟩, congrArg Subtype.val ((d i).apply_symm_apply _)⟩
  have hcuffs : range (fun i => range (c i)) = GraphMinor.Surface.cuffs Y := by
    ext C
    constructor
    · rintro ⟨i, rfl⟩
      change range (c i) ∈ GraphMinor.Surface.cuffs Y
      rw [htrace]
      exact (e i).property
    · intro hC
      refine ⟨e.symm ⟨C, hC⟩, ?_⟩
      change range (c (e.symm ⟨C, hC⟩)) = C
      rw [htrace]
      exact congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨Fintype.card ι, c, ?_, ?_, ?_, hcuffs⟩
  · intro i z w hzw
    exact (d i).injective (Subtype.ext hzw)
  · intro i j hij
    rw [htrace, htrace]
    exact GraphMinor.Surface.cuffs_disjoint (e i).property (e j).property
      (fun h => hij (e.injective (Subtype.ext h)))
  · rw [← sUnion_range, hcuffs]
    exact GraphMinor.Surface.sUnion_cuffs

/-- Every compact Hausdorff surface has an actual finite embedded-circle
census of its entire intrinsic boundary. The ranges enumerate all cuffs. -/
theorem exists_intrinsic_boundary_circle_census
    {Y : Type*} [TopologicalSpace Y] (hY : GraphMinor.Surface.IsSurface Y) :
    ∃ (n : ℕ) (c : Fin n → C(Circle, Y)),
      (∀ i, Function.Injective (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (⋃ i, range (c i)) = GraphMinor.Surface.bd Y ∧
      range (fun i => range (c i)) = GraphMinor.Surface.cuffs Y := by
  exact exists_intrinsic_boundary_circle_census_of_cuffs (GraphMinor.Surface.cuff_statement Y hY).2

/-- The completed original cut has finitely many actual disjoint embedded
boundary circles covering exactly its retained cut sides and enumerating its
whole intrinsic cuff family. No pants type or boundary count is assumed. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_boundary_circle_census
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (hcompact : IsCompact (closure P)) (W : HubbardCutCompletion M P s) :
    ∃ (n : ℕ) (c : Fin n → C(Circle, HubbardCut M P s)),
      (∀ i, Function.Injective (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (⋃ i, range (c i)) = (range W.inclusion)ᶜ ∧
      range (fun i => range (c i)) = GraphMinor.Surface.cuffs (HubbardCut M P s) ∧
      (⋃ i, W.projection '' range (c i)) = frontier P := by
  obtain ⟨n, c, hinj, hpair, hbd, hcuffs⟩ := exists_intrinsic_boundary_circle_census
    (M.geodesicComplementCut_isSurface L hL hdis hgeo P hP s hcompact)
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  rw [M.geodesicComplementCut_boundary_eq L hL hgeo' P hP s W] at hbd
  refine ⟨n, c, hinj, hpair, hbd, hcuffs, ?_⟩
  rw [← image_iUnion, hbd]
  exact M.geodesicComplementCut_boundary_projection L hL hdis hgeo P hP s W

end LowDimensionalTopology.Geometry.Surfaces
