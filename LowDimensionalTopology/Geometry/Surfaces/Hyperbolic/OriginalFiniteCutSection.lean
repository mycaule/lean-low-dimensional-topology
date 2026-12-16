/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutProjection

/-! Extending the open-piece inclusion over retained boundary components. -/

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

/-- A connected interior neighbourhood stays connected when lifted in its
entirety to the completion. All points over the retained boundary are limits
of interior points in this same neighbourhood. -/
theorem project_preimage_preconnected {V : Set S} (ho : IsOpen V) (hv : V ⊆ j.val)
    (hconn : IsPreconnected (V ∩ (U : Set S))) :
    IsPreconnected (D.project hfin j ⁻¹' V) := by
  let B := V ∩ (U : Set S)
  let T := D.project hfin j ⁻¹' V
  let f : B → D.openPiece j := fun x =>
    ⟨i x.val, x.val, ⟨hv x.property.1, x.property.2⟩, rfl⟩
  have hf : Continuous f := (i.continuous.comp continuous_subtype_val).subtype_mk _
  let := isPreconnected_iff_preconnectedSpace.mp hconn
  have hpre : IsPreconnected (T ∩ range (W).inclusion) := by
    have he : T ∩ range (W).inclusion = range ((W).inclusion ∘ f) := by
      ext z
      constructor
      · rintro ⟨hz, p, rfl⟩
        refine ⟨⟨_, hz, (D.project_inclusion hfin j p).2⟩, congrArg (W).inclusion ?_⟩
        exact Subtype.ext ((D.project_apply hfin j _).trans ((W).projection_inclusion p))
      · rintro ⟨x, rfl⟩
        have hp : D.project hfin j ((W).inclusion (f x)) = x.val := by
          apply D.embedding.injective
          rw [D.project_apply, (W).projection_inclusion]
        exact ⟨(show D.project hfin j ((W).inclusion (f x)) ∈ V from hp.symm ▸ x.property.1), f x, rfl⟩
    rw [he]
    exact isPreconnected_range ((W).inclusion_open.continuous.comp hf)
  exact hpre.subset_closure inter_subset_left
    (subset_closure_inter_of_dense_open (W).inclusion_dense (ho.preimage (D.project hfin j).continuous))

/-- No artificial second side appears over a point of the retained surface.
The whole inverse image of a small neighbourhood projects isometrically. -/
theorem exists_project_isometric (x : j.val) :
    letI := (W).cutMetric
    ∃ V : Set S, IsOpen V ∧ x.val ∈ V ∧ V ⊆ j.val ∧
      ∀ b ∈ D.project hfin j ⁻¹' V, ∀ c ∈ D.project hfin j ⁻¹' V,
        dist b c = G.metric.dist (D.project hfin j b) (D.project hfin j c) := by
  let := (W).cutMetric
  let := G.metric.replaceTopology G.topology_eq
  obtain ⟨a, ha⟩ := (D.project_range hfin j).symm.subset (subset_closure x.property)
  obtain ⟨O, hO, he⟩ := D.project_locally_isometric hfin j a
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hO
  obtain ⟨V, ho, hx, hv, hc⟩ := G.exists_connected_approach
    ((D.isOpen_piece j).inter Metric.isOpen_ball)
    (show x.val ∈ j.val ∩ Metric.ball x.val r from ⟨x.property, Metric.mem_ball_self hr⟩)
  have hv' : V ⊆ j.val := hv.trans inter_subset_left
  let T := D.project hfin j ⁻¹' V
  have hT : IsPreconnected T := D.project_preimage_preconnected hfin j ho hv' hc
  have hsub : T ⊆ Metric.ball a r := by
    have hat : a ∈ T := (show D.project hfin j a ∈ V from ha.symm ▸ hx)
    apply hT.subset_of_closure_inter_subset Metric.isOpen_ball ⟨a, hat, Metric.mem_ball_self hr⟩
    rintro b ⟨hb, ht⟩
    have hbo := hball (Metric.closure_ball_subset_closedBall hb)
    rw [Metric.mem_ball, he b hbo a (hball (Metric.mem_closedBall_self hr.le)), ha]
    exact (hv ht).2
  refine ⟨V, ho, hx, hv', fun b hb c hc' => ?_⟩
  exact he b (hball (Metric.ball_subset_closedBall (hsub hb))) c
    (hball (Metric.ball_subset_closedBall (hsub hc')))

/-- Recover the unique completed lift of every original point of this piece. -/
def includePiece (x : j.val) : Z :=
  ((D.project_range hfin j).symm.subset (subset_closure x.property)).choose

theorem project_includePiece (x : j.val) :
    D.project hfin j (D.includePiece hfin j x) = x.val :=
  ((D.project_range hfin j).symm.subset (subset_closure x.property)).choose_spec

theorem includePiece_local (a : j.val) :
    letI := (W).cutMetric
    ∃ V ∈ 𝓝 a, ∀ b ∈ V, ∀ c ∈ V,
      dist (D.includePiece hfin j b) (D.includePiece hfin j c) = G.metric.dist b.val c.val := by
  let := (W).cutMetric
  obtain ⟨V, ho, hx, _, he⟩ := D.exists_project_isometric hfin j a
  refine ⟨Subtype.val ⁻¹' V, (ho.preimage continuous_subtype_val).mem_nhds hx, ?_⟩
  intro b hb c hc
  have hv (p : j.val) (hp : p.val ∈ V) : D.includePiece hfin j p ∈ D.project hfin j ⁻¹' V := by
    rw [mem_preimage, D.project_includePiece]
    exact hp
  rw [he _ (hv b hb) _ (hv c hc), D.project_includePiece, D.project_includePiece]

theorem includePiece_interior :
    D.includePiece hfin j '' {x : j.val | x.val ∈ U} = range (W).inclusion := by
  let := (W).cutMetric
  have hlift (x : j.val) (a : Z) (ha : D.project hfin j a = x.val) :
      D.includePiece hfin j x = a := by
    obtain ⟨V, _, hx, _, he⟩ := D.exists_project_isometric hfin j x
    apply dist_eq_zero.mp
    rw [he _ (by rw [mem_preimage, D.project_includePiece]; exact hx) _
      (by rw [mem_preimage, ha]; exact hx), D.project_includePiece, ha]
    exact @dist_self _ (G.metric.replaceTopology G.topology_eq).toPseudoMetricSpace x.val
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    let p : D.openPiece j := ⟨i x.val, x.val, ⟨x.property, hx⟩, rfl⟩
    refine ⟨p, (hlift x _ ?_).symm⟩
    exact D.embedding.injective ((D.project_apply hfin j _).trans ((W).projection_inclusion p))
  · rintro ⟨p, rfl⟩
    have h := D.project_inclusion hfin j p
    exact ⟨⟨_, h.1⟩, h.2, hlift _ _ rfl⟩

theorem includePiece_embedding : IsEmbedding (D.includePiece hfin j) := by
  let := (W).cutMetric
  let := G.metric.replaceTopology G.topology_eq
  apply IsEmbedding.of_comp _ (D.project hfin j).continuous
  · rw [show D.project hfin j ∘ D.includePiece hfin j = Subtype.val from
      funext (D.project_includePiece hfin j)]
    exact IsEmbedding.subtypeVal
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨V, hv, he⟩ := D.includePiece_local hfin j a
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hv
  refine Metric.continuousAt_iff.mpr (fun ε hε => ⟨min ε r, lt_min hε hr, ?_⟩)
  intro b hb
  rw [he b (hsub (lt_min_iff.mp hb).2) a (mem_of_mem_nhds hv)]
  exact (lt_min_iff.mp hb).1

theorem includePiece_dense : DenseRange (D.includePiece hfin j) :=
  (W).inclusion_dense.mono ((D.includePiece_interior hfin j).symm.subset.trans
    (image_subset_range _ _))

end OriginalFiniteCutAmbient

end LowDimensionalTopology.Geometry.Surfaces
