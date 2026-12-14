module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalRegionEmbeddingLength

/-!
# Intrinsic completion in the actual retained source surface

A closed isometric inclusion into a whole hyperbolic model transports an
actual ambient cut back to its original source region. The result is the
genuine uniform completion of that region, with its original intrinsic BV
metric and its actual closed projection to the unchanged source surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology UniformSpace
open scoped UpperHalfPlane ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

set_option backward.isDefEq.respectTransparency false in
/-- Pull an actual convex Hubbard cut back through the original closed
isometric inclusion. The completed carrier is the actual uniform completion
of P, and the resulting projection still lands in the same original S. -/
theorem exists_originalEmbeddedIntrinsicCompletion
    {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    {R : RiemannSurface Y} (M : HyperbolicSurfaceModel R)
    (j : S → Y) (hj : IsClosedEmbedding j)
    {P : Set S} {Q : Set Y} (E : P ≃ₜ Q)
    (hE : ∀ a : P, (E a).val = j a.val)
    (hmetric : ∀ a b : P, G.metric.dist a.val b.val = M.distance (E a).val (E b).val)
    (s : M.discCover ⁻¹' Q) (hQ : IsOpen Q) (hconn : IsPathConnected Q)
    (hconv : HConvex ((pantsNielsenExtensionModel M Q s).halfPlaneCover ⁻¹'
      pantsNielsenKernel M Q s))
    (hclosed : IsClosed (M.discCover '' hubbardClosedLift M Q s))
    (W : HubbardCutCompletion M Q s) (hW : IsClosedEmbedding W.projection) :
    ∃ V : OriginalIntrinsicCutCompletion G P, IsClosedEmbedding V.project ∧
      ∃ e : (let := V.completedMetric; let := W.cutMetric;
          V.Completed ≃ᵢ HubbardCut M Q s),
        (∀ a : P, e (V.inclusion a) = W.inclusion (E a)) ∧
        ∀ x : V.Completed, j (V.project x) = W.projection (e x) := by
  let := W.cutMetric
  let := W.openMetric
  let mP : MetricSpace P := E.isEmbedding.comapMetricSpace E
  let := mP
  let : CompleteSpace (HubbardCut M Q s) := W.cutMetric_complete
  let k : P → HubbardCut M Q s := W.inclusion ∘ E
  have hk : Isometry k := W.inclusion_isometry.comp (Isometry.of_dist_eq (fun _ _ => rfl))
  have he : Isometry (Completion.extension k) := hk.completion_extension
  have hd : DenseRange (Completion.extension k) := by
    apply W.inclusion_dense.mono
    rintro y ⟨a, rfl⟩
    refine ⟨(E.symm a : Completion P), ?_⟩
    rw [Completion.extension_coe hk.uniformContinuous]
    change W.inclusion (E (E.symm a)) = _
    rw [E.apply_symm_apply]
  have hs : Function.Surjective (Completion.extension k) := by
    intro y
    have hy := hd y
    rw [he.isClosedEmbedding.isClosed_range.closure_eq] at hy
    exact hy
  let ec : Completion P ≃ᵢ HubbardCut M Q s :=
    { Equiv.ofBijective (Completion.extension k) ⟨he.injective, hs⟩ with isometry_toFun := he }
  have hec (a : P) : ec (a : Completion P) = W.inclusion (E a) :=
    Completion.extension_coe hk.uniformContinuous a
  have hQeq : Q = j '' P := by
    ext y
    constructor
    · intro hy
      refine ⟨(E.symm ⟨y, hy⟩).val, (E.symm ⟨y, hy⟩).property, ?_⟩
      exact (hE (E.symm ⟨y, hy⟩)).symm.trans
        (congrArg Subtype.val (E.apply_symm_apply ⟨y, hy⟩))
    · rintro ⟨x, hx, rfl⟩
      exact (hE ⟨x, hx⟩) ▸ (E ⟨x, hx⟩).property
  have hwrange : range W.projection = j '' closure P := by
    rw [hubbardCut_projection_range_eq_closure M Q s hconn hclosed W, hQeq,
      hj.closure_image_eq]
  have hwj (x : HubbardCut M Q s) : W.projection x ∈ range j := by
    have hx : W.projection x ∈ j '' closure P := hwrange ▸ mem_range_self x
    exact image_subset_range j _ hx
  let H : S ≃ₜ range j := hj.isEmbedding.toHomeomorph
  let π : C(HubbardCut M Q s, S) :=
    ⟨fun x => H.symm ⟨W.projection x, hwj x⟩,
      H.symm.continuous.comp (W.projection.continuous.subtype_mk _)⟩
  have hπ (x : HubbardCut M Q s) : j (π x) = W.projection x :=
    congrArg Subtype.val (H.apply_symm_apply ⟨W.projection x, hwj x⟩)
  have hπrange : range π = closure P := by
    apply subset_antisymm
    · rintro z ⟨x, rfl⟩
      have hx : W.projection x ∈ j '' closure P := hwrange ▸ mem_range_self x
      obtain ⟨a, ha, heq⟩ := hx
      have hxa : π x = a := hj.injective ((hπ x).trans heq.symm)
      exact hxa.symm ▸ ha
    · intro a ha
      have hja : j a ∈ range W.projection := hwrange.symm ▸ mem_image_of_mem j ha
      obtain ⟨x, hx⟩ := hja
      exact ⟨x, hj.injective ((hπ x).trans hx)⟩
  let V : OriginalIntrinsicCutCompletion G P :=
    { metric := mP
      topology_eq := rfl
      distance_original := by
        intro a b
        change (let := W.openMetric; edist (E a) (E b)) = originalRegionLengthInf G P a b
        exact (W.distance_original (E a) (E b)).trans
          (originalRegionLengthInf_eq_hubbard_of_region_isometry G M E hmetric s hQ hconn hconv a b).symm
      projection := π.comp ⟨ec, ec.continuous⟩
      projection_inclusion := by
        intro a
        apply hj.injective
        change j (π (ec (a : Completion P))) = j a.val
        rw [hπ, hec, W.projection_inclusion]
        exact hE a
      projection_range := by
        change range (π ∘ ec) = closure P
        rw [range_comp, ec.surjective.range_eq, image_univ, hπrange] }
  have hVp (x : V.Completed) : j (V.project x) = W.projection (ec x) := hπ (ec x)
  have hVclosed : IsClosedEmbedding V.project := by
    apply Topology.IsClosedEmbedding.of_comp hj.isEmbedding
    have hcomp : j ∘ V.project = W.projection ∘ ec := funext hVp
    rw [hcomp]
    exact hW.comp ec.toHomeomorph.isClosedEmbedding
  exact ⟨V, hVclosed, ec, hec, hVp⟩

end LowDimensionalTopology.Geometry.Surfaces
