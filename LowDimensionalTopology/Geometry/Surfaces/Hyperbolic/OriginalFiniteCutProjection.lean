/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutKernelDistance
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneCoverMetric

/-! Local isometry of the ambient completion projection on each retained side. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open LowDimensionalTopology.Geometry.Teichmuller

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

namespace OriginalFiniteCutAmbient

variable (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)

variable (j : HubbardPieceIndex C)
local notation "W" => D.cut hfin j
local notation "Z" => HubbardCut M (D.openPiece j) (D.lift hfin j)

theorem ambient_projection_range :
    range (W).projection = i '' closure j.val :=
  (M.geodesicComplementCut_projection_range L D.finite D.disjoint D.geodesic (D.openPiece j)
    (D.openPiece_mem hfin j) (D.lift hfin j) W).trans (D.openPiece_closure j)

/-- Return the actual point of the original surface even on a retained side. -/
def project : C(Z, S) :=
  let H : S ≃ₜ range i := D.embedding.isEmbedding.toHomeomorph
  have h (a : Z) : (W).projection a ∈ range i := image_subset_range i _
    ((D.ambient_projection_range hfin j).subset (mem_range_self a))
  ⟨fun a => H.symm ⟨(W).projection a, h a⟩,
    H.symm.continuous.comp ((W).projection.continuous.subtype_mk _)⟩

theorem project_apply (a : Z) : i (D.project hfin j a) = (W).projection a :=
  congrArg Subtype.val (D.embedding.isEmbedding.toHomeomorph.apply_symm_apply _)

theorem project_range : range (D.project hfin j) = closure j.val := by
  apply D.embedding.injective.image_injective
  rw [← range_comp, show i ∘ D.project hfin j = (W).projection from funext (D.project_apply hfin j)]
  exact D.ambient_projection_range hfin j

theorem project_inclusion (p : D.openPiece j) : D.project hfin j ((W).inclusion p) ∈
    j.val ∩ (U : Set S) := by
  rw [← D.embedding.injective.mem_set_image (s := j.val ∩ (U : Set S)),
    D.project_apply, (W).projection_inclusion]
  exact p.property

/-- Every completed point has a neighbourhood on which its projection to the
original surface preserves all pairwise distances, including at a cuff. -/
theorem project_locally_isometric (a : Z) :
    letI := (W).cutMetric
    ∃ O ∈ 𝓝 a, ∀ b ∈ O, ∀ c ∈ O,
      dist b c = G.metric.dist (D.project hfin j b) (D.project hfin j c) := by
  let := (W).cutMetric
  let N := pantsNielsenExtensionModel M (D.openPiece j) (D.lift hfin j)
  let F : Z → PantsNielsenExtension M (D.openPiece j) (D.lift hfin j) :=
    Subtype.val ∘ hubbardCutClosedKernelHomeomorph M (D.openPiece j) (D.lift hfin j)
  have hc : Continuous F := continuous_subtype_val.comp
    (hubbardCutClosedKernelHomeomorph M (D.openPiece j) (D.lift hfin j)).continuous
  obtain ⟨u, hu⟩ := N.halfPlaneCover_surjective (F a)
  obtain ⟨r, hr, hN⟩ := N.exists_halfPlaneCover_isometryOn_ball u
  obtain ⟨d, hd, hM⟩ := M.exists_halfPlaneCover_isometryOn_ball u
  let O := N.halfPlaneCover '' Metric.ball u (min r d)
  have ho : O ∈ 𝓝 (F a) := (N.halfPlaneCover_covering.isOpenMap _ Metric.isOpen_ball).mem_nhds
    ⟨u, Metric.mem_ball_self (lt_min hr hd), hu⟩
  refine ⟨F ⁻¹' O, hc.continuousAt.preimage_mem_nhds ho, ?_⟩
  rintro b ⟨v, hv, hb⟩ c ⟨w, hw, hc'⟩
  rw [← D.distance, D.project_apply, D.project_apply,
    HubbardCutCompletion.projection_eq_extension_projection,
    HubbardCutCompletion.projection_eq_extension_projection]
  let π := pantsNielsenExtensionProjection M (D.openPiece j) (D.lift hfin j)
  have hbc : dist b c = N.distance (F b) (F c) := D.cut_dist hfin j b c
  rw [hbc]
  change _ = M.distance (π (F b)) (π (F c))
  rw [← hb, ← hc']
  have hv' := lt_min_iff.mp (Metric.mem_ball.mp hv)
  have hw' := lt_min_iff.mp (Metric.mem_ball.mp hw)
  exact (hN v hv'.1 w hw'.1).trans (hM v hv'.2 w hw'.2).symm

end OriginalFiniteCutAmbient

end LowDimensionalTopology.Geometry.Surfaces
