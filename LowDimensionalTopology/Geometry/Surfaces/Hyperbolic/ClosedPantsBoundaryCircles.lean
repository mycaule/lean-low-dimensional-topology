/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteCutBoundaryCompact
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenBoundaryEssential

/-!
# Essential circles of the whole original cut boundary

Each genuine intrinsic boundary circle lives in the unchanged exact-stabilizer
extension. A nullhomotopy would lift it into one actual complete frontier line,
which cannot contain an embedded circle. Thus the entire finite boundary
census is essential before pants recognition or a three-cuff count.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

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

/-- Every actual native frontier component in the full kernel preimage is
an entire complete line. -/
theorem HyperbolicSurfaceModel.geodesicComplement_kernel_frontier_line_component
    (u : ℍ)
    (hu : u ∈ frontier ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹'
      pantsNielsenKernel M P s)) :
    ∃ l : HalfPlaneLine, u ∈ l.carrier ∧
      connectedComponentIn (frontier ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹'
        pantsNielsenKernel M P s)) u = l.carrier := by
  apply exists_line_component_of_closed_locally_lines isClosed_frontier ?_ u hu
  intro v hv
  obtain ⟨l, hl⟩ := M.geodesicComplement_nativeKernel_line_germs L hL hdis hgeo P hP s v hv
  obtain ⟨V, hVsub, hV, hvV⟩ := mem_nhds_iff.mp hl
  refine ⟨l, (hVsub hvV).mp hv, V, hV, hvV, ?_⟩
  ext w
  exact and_congr_left (fun hwV => hVsub hwV)

/-- An actual embedded circle on the whole original kernel frontier is
essential in the same exact-stabilizer extension. -/
theorem HyperbolicSurfaceModel.geodesicComplement_kernel_boundary_circle_essential
    (c : C(Circle, PantsNielsenExtension M P s)) (hinj : Function.Injective c)
    (hbd : range c ⊆ frontier (pantsNielsenKernel M P s)) : ¬ c.Nullhomotopic := by
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  intro hnull
  obtain ⟨f, hf⟩ := Auxiliary.Topology.exists_cover_lift_of_nullhomotopic
    N.halfPlaneCover_covering N.halfPlaneCover_surjective c hnull
  have hmem (z : Circle) : f z ∈ frontier (N.halfPlaneCover ⁻¹' K) := by
    rw [← N.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      N.halfPlaneCover_covering.continuous]
    change N.halfPlaneCover (f z) ∈ frontier K
    have heq : N.halfPlaneCover (f z) = c z := congrFun hf z
    exact heq.symm ▸ hbd (mem_range_self z)
  obtain ⟨l, _hz, hl⟩ := M.geodesicComplement_kernel_frontier_line_component
    L hL hdis hgeo P hP s (f 1) (hmem 1)
  have hsub : range f ⊆ connectedComponentIn (frontier (N.halfPlaneCover ⁻¹' K)) (f 1) :=
    (isPreconnected_range f.continuous).subset_connectedComponentIn (mem_range_self 1)
      (fun _ hw => by obtain ⟨z, rfl⟩ := hw; exact hmem z)
  apply l.not_injective_circle_map f (fun z => hl ▸ hsub (mem_range_self z))
  intro z w hzw
  apply hinj
  exact (congrFun hf z).symm.trans
    ((congrArg N.halfPlaneCover hzw).trans (congrFun hf w))

omit hdis in
/-- The literal cut boundary realizes the entire actual kernel frontier.
The embedding here is into the same extension, before the ambient projection
can identify two retained cut sides. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_boundary_image_kernel
    (W : HubbardCutCompletion M P s) :
    (fun a : HubbardCut M P s => (hubbardCutClosedKernelHomeomorph M P s a).val) ''
      (range W.inclusion)ᶜ = frontier (pantsNielsenKernel M P s) := by
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  have hopen : IsOpen (pantsNielsenKernel M P s) := isOpen_openLiftKernel M P s
    (M.geodesicComplement_open_pathConnected L hL hgeo' P hP).1
  rw [hopen.frontier_eq]
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(hubbardCutClosedKernelHomeomorph M P s a).property, ?_⟩
    exact fun h => ha ((HubbardCutCompletion.mem_inclusion_range_iff_kernel M P s W a).mpr h)
  · rintro ⟨hy, hn⟩
    refine ⟨(hubbardCutClosedKernelHomeomorph M P s).symm ⟨y, hy⟩, ?_, ?_⟩
    · rw [mem_compl_iff, HubbardCutCompletion.mem_inclusion_range_iff_kernel,
        Homeomorph.apply_symm_apply]
      exact hn
    · exact congrArg Subtype.val ((hubbardCutClosedKernelHomeomorph M P s).apply_symm_apply _)

/-- Every finite actual finite cut has a finite disjoint census of
essential embedded circles covering its whole intrinsic kernel frontier.
The integer is produced and is not assumed to equal three. -/
theorem HyperbolicSurfaceModel.finiteCut_kernel_essential_circle_census
    (W : HubbardCutCompletion M P s) :
    ∃ (n : ℕ) (c : Fin n → EssentialSimpleCircle (PantsNielsenExtension M P s)),
      Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val)) ∧
      (⋃ i, range (c i).val) = frontier (pantsNielsenKernel M P s) := by
  obtain ⟨n, b, hinj, hdisj, hbd, _hcuffs, _hproj⟩ :=
    M.finiteCut_boundary_circle_census L hL hdis hgeo P hP s W
  let E : C(HubbardCut M P s, PantsNielsenExtension M P s) :=
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C(closure (pantsNielsenKernel M P s), PantsNielsenExtension M P s)).comp
      (ContinuousMap.ofClass (hubbardCutClosedKernelHomeomorph M P s))
  have hEinj : Function.Injective E :=
    Subtype.val_injective.comp (hubbardCutClosedKernelHomeomorph M P s).injective
  let d (i : Fin n) : C(Circle, PantsNielsenExtension M P s) := E.comp (b i)
  have htrace (i : Fin n) : range (d i) = E '' range (b i) := range_comp E (b i)
  have hdfront : (⋃ i, range (d i)) = frontier (pantsNielsenKernel M P s) := by
    simp_rw [htrace]
    rw [← image_iUnion, hbd]
    exact M.geodesicComplementCut_boundary_image_kernel L hL hgeo P hP s W
  have hdi (i : Fin n) : Function.Injective (d i) := hEinj.comp (hinj i)
  let c (i : Fin n) : EssentialSimpleCircle (PantsNielsenExtension M P s) :=
    ⟨d i, hdi i, M.geodesicComplement_kernel_boundary_circle_essential
      L hL hdis hgeo P hP s (d i) (hdi i)
      (fun _ hy => hdfront ▸ mem_iUnion.mpr ⟨i, hy⟩)⟩
  refine ⟨n, c, ?_, hdfront⟩
  intro i j hij
  change Disjoint (range (d i)) (range (d j))
  rw [htrace, htrace]
  exact Set.disjoint_image_of_injective hEinj (hdisj hij)

/-- Specialization to a piece with compact closure. -/
theorem HyperbolicSurfaceModel.geodesicComplement_kernel_essential_circle_census
    (_hcompact : IsCompact (closure P)) (W : HubbardCutCompletion M P s) :
    ∃ (n : ℕ) (c : Fin n → EssentialSimpleCircle (PantsNielsenExtension M P s)),
      Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val)) ∧
      (⋃ i, range (c i).val) = frontier (pantsNielsenKernel M P s) :=
  M.finiteCut_kernel_essential_circle_census L hL hdis hgeo P hP s W

end LowDimensionalTopology.Geometry.Surfaces
