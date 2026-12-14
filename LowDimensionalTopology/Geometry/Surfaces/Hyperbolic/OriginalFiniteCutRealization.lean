/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutIntrinsicDistance

/-! The actual intrinsic completion, including every retained original boundary point. -/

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

open UniformSpace

variable (j : HubbardPieceIndex C)
local notation "W" => D.cut hfin j
local notation "Z" => HubbardCut M (D.openPiece j) (D.lift hfin j)

local notation "k" => D.includePiece hfin j
local notation "L₀" => originalRegionLengthInf G j.val

/-- The pullback completion is isometric to the whole literal cut, and both the
original projection and the open core are identified pointwise. -/
theorem exists_realization : Nonempty (D.Realization hfin j) := by
  let := (W).cutMetric
  let m := (D.includePiece_embedding hfin j).comapMetricSpace (k)
  let := m
  let : CompleteSpace Z := (W).cutMetric_complete
  have hk : Isometry (k) := Isometry.of_dist_eq (fun _ _ => rfl)
  have he := hk.completion_extension
  have hd : DenseRange (Completion.extension (k)) := by
    apply (D.includePiece_dense hfin j).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨(x : Completion j.val), Completion.extension_coe hk.uniformContinuous x⟩
  have hs : Function.Surjective (Completion.extension (k)) := by
    intro y
    have hy := hd y
    rw [he.isClosedEmbedding.isClosed_range.closure_eq] at hy
    exact hy
  let E : Completion j.val ≃ᵢ Z :=
    { Equiv.ofBijective (Completion.extension (k)) ⟨he.injective, hs⟩ with isometry_toFun := he }
  have hcoe (a : j.val) : E (a : Completion j.val) = k a :=
    Completion.extension_coe hk.uniformContinuous a
  let V : OriginalIntrinsicCutCompletion G j.val :=
    { metric := m
      topology_eq := rfl
      distance_original := D.includePiece_edist_eq hfin j
      projection := (D.project hfin j).comp ⟨E, E.continuous⟩
      projection_inclusion := by
        intro a
        change D.project hfin j (E (a : Completion j.val)) = a.val
        rw [hcoe, D.project_includePiece]
      projection_range := by
        change range (D.project hfin j ∘ E) = closure j.val
        rw [range_comp, E.surjective.range_eq, image_univ, D.project_range] }
  refine ⟨V, E, fun a => D.project_apply hfin j (E a), ?_⟩
  have hf : E ∘ V.inclusion = k := funext hcoe
  rw [image_image, ← D.includePiece_interior hfin j]
  exact congrArg (fun f => f '' {a : j.val | a.val ∈ U}) hf

end OriginalFiniteCutAmbient

end LowDimensionalTopology.Geometry.Surfaces
