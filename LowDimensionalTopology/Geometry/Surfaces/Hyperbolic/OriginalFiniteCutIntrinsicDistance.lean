/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutLength

/-! Completion of the intrinsic comparison at retained original boundary points. -/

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

local notation "k" => D.includePiece hfin j
local notation "L₀" => originalRegionLengthInf G j.val

include D

theorem exists_interior_approximation (a : j.val) :
    ∃ f : ℕ → j.val, (∀ n, (f n).val ∈ U) ∧ Tendsto f atTop (𝓝 a) := by
  let := G.metric.replaceTopology G.topology_eq
  have h : a ∈ closure {x : j.val | x.val ∈ U} := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    have he : Subtype.val '' {x : j.val | x.val ∈ U} = j.val ∩ (U : Set S) := by
      ext y
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.property, hx⟩, fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩⟩
    rw [he]
    exact subset_closure_inter_of_dense_open D.dense_interior (D.isOpen_piece j) a.property
  exact mem_closure_iff_seq_limit.mp h

theorem tendsto_length_self (a : j.val) (f : ℕ → j.val) (ht : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun n => L₀ a (f n)) atTop (𝓝 0) ∧
      Tendsto (fun n => L₀ (f n) a) atTop (𝓝 0) := by
  let := G.metric.replaceTopology G.topology_eq
  obtain ⟨V, ho, ha, _, hv⟩ := Auxiliary.Topology.exists_local_region_variationInf_eq_edist
    G.length_distance j.val (D.isOpen_piece j) a.val a.property
  have h := (continuous_subtype_val.tendsto a).comp ht
  have he : ∀ᶠ n in atTop, (f n).val ∈ V := h.eventually (ho.mem_nhds ha)
  have h₁ : Tendsto (fun n => edist a.val (f n).val) atTop (𝓝 0) := by
    simpa only [Function.comp_def, edist_self] using
      (tendsto_const_nhds (x := a.val)).edist h
  have h₂ : Tendsto (fun n => edist (f n).val a.val) atTop (𝓝 0) := by
    simpa only [Function.comp_def, edist_self] using
      h.edist (tendsto_const_nhds (x := a.val))
  exact ⟨h₁.congr' (he.mono fun n hn => (hv a (f n) ha hn).symm),
    h₂.congr' (he.mono fun n hn => (hv (f n) a hn ha).symm)⟩

/-- Including the original cuffs does not change the intrinsic completion.
Both distances are compared on the actual original carrier. -/
theorem includePiece_edist_eq (a b : j.val) :
    letI := (W).cutMetric
    edist (k a) (k b) = L₀ a b := by
  let := (W).cutMetric
  apply le_antisymm (D.includePiece_edist_le hfin j a b)
  obtain ⟨u, hu, hua⟩ := D.exists_interior_approximation j a
  obtain ⟨v, hv, hvb⟩ := D.exists_interior_approximation j b
  have hc := (D.includePiece_embedding hfin j).continuous
  have h₁ := (D.tendsto_length_self j a u hua).1
  have h₂ := (D.tendsto_length_self j b v hvb).2
  have h₀ := ((hc.tendsto a).comp hua).edist ((hc.tendsto b).comp hvb)
  have hh := h₁.add (h₀.add h₂)
  rw [add_zero, zero_add] at hh
  apply ge_of_tendsto hh
  refine Filter.Eventually.of_forall fun n => ?_
  exact (originalRegionLengthInf_triangle G a (u n) b).trans (add_le_add le_rfl
    ((originalRegionLengthInf_triangle G (u n) (v n) b).trans
      (add_le_add (D.length_le_includePiece_edist_of_interior hfin j _ _ (hu n) (hv n)) le_rfl)))

end OriginalFiniteCutAmbient

end LowDimensionalTopology.Geometry.Surfaces
