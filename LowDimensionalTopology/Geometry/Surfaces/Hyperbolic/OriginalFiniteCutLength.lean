/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutSection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalRegionLengthTriangle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalRegionEmbeddingLength

/-! Comparison of actual intrinsic path lengths before and after retaining old cuffs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open LowDimensionalTopology.Unproved.Teichmuller

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

namespace OriginalFiniteCutAmbient

variable (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)

variable (j : HubbardPieceIndex C)
local notation "W" => D.cut hfin j
local notation "Z" => HubbardCut M (D.openPiece j) (D.lift hfin j)

local notation "k" => D.includePiece hfin j
local notation "L₀" => originalRegionLengthInf G j.val

/-- A path in the original piece lifts without changing its actual total variation.
This includes paths which can run along the old geodesic boundary. -/
theorem includePiece_edist_le (a b : j.val) :
    letI := (W).cutMetric
    edist (k a) (k b) ≤ L₀ a b := by
  let := (W).cutMetric
  let := G.metric.replaceTopology G.topology_eq
  apply le_iInf
  intro γ
  apply le_iInf
  intro hγ
  let p : I → j.val := fun t => ⟨γ t, hγ t⟩
  have hp : Continuous p := γ.continuous.subtype_mk _
  have hvar : eVariationOn (k ∘ p) univ = eVariationOn γ univ := by
    apply Auxiliary.Topology.eVariationOn_unit_eq_of_locally_pair_edist_eq
    intro t
    obtain ⟨V, hv, he⟩ := D.includePiece_local hfin j (p t)
    refine ⟨p ⁻¹' V, hp.continuousAt.preimage_mem_nhds hv, ?_⟩
    intro s hs u hu
    rw [edist_dist, edist_dist, Function.comp_apply, Function.comp_apply,
      he _ hs _ hu]
  have h₀ : p 0 = a := Subtype.ext γ.source
  have h₁ : p 1 = b := Subtype.ext γ.target
  rw [← hvar]
  simpa only [Function.comp_apply, h₀, h₁] using eVariationOn.edist_le (k ∘ p)
    (mem_univ (0 : I)) (mem_univ (1 : I))

/-- Between original interior points the open-piece infimum gives the reverse
inequality, since every such path also stays in the retained piece. -/
theorem length_le_includePiece_edist_of_interior (a b : j.val)
    (ha : a.val ∈ U) (hb : b.val ∈ U) :
    letI := (W).cutMetric
    L₀ a b ≤ edist (k a) (k b) := by
  let := (W).cutMetric
  let := G.metric.replaceTopology G.topology_eq
  let P := j.val ∩ (U : Set S)
  let E : P ≃ₜ D.openPiece j := D.embedding.isEmbedding.homeomorphImage P
  have he (p : P) : (E p).val = i p.val := rfl
  have hdist (p q : P) : G.metric.dist p.val q.val = M.distance (E p).val (E q).val := by
    rw [he, he, D.distance]
  let x : P := ⟨a.val, a.property, ha⟩
  let y : P := ⟨b.val, b.property, hb⟩
  have hI (p : j.val) (hp : p.val ∈ U) :
      k p = (W).inclusion (E ⟨p.val, p.property, hp⟩) := by
    obtain ⟨q, hq⟩ := (D.includePiece_interior hfin j).subset (mem_image_of_mem (k)
      (show p ∈ {x : j.val | x.val ∈ U} from hp))
    have heq : q = E ⟨p.val, p.property, hp⟩ := by
      apply Subtype.ext
      rw [← (W).projection_inclusion q, hq, ← D.project_apply, D.project_includePiece, he]
    exact hq.symm.trans (congrArg (W).inclusion heq)
  obtain ⟨ho, hc⟩ := M.geodesicComplement_open_pathConnected L D.finite D.traces _
    (D.openPiece_mem hfin j)
  have hconv := M.geodesicComplement_kernel_preimage_hConvex L D.traces _
    (D.openPiece_mem hfin j) (D.lift hfin j)
  have hupper : L₀ a b ≤ originalRegionLengthInf G P x y := by
    apply le_iInf
    intro γ
    apply le_iInf
    intro hγ
    exact iInf_le_of_le γ (iInf_le _ (fun t => (hγ t).1))
  refine hupper.trans_eq ?_
  rw [hI a ha, hI b hb]
  exact (originalRegionLengthInf_eq_hubbard_of_region_isometry G M E hdist (D.lift hfin j)
    ho hc hconv x y).trans ((W).distance_original _ _).symm

end OriginalFiniteCutAmbient

end LowDimensionalTopology.Geometry.Surfaces
