/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutLift

/-! The intrinsic completion metric equals the metric on the actual closed kernel. -/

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

/-- The metric identity extends to the full retained boundary by density of both
arguments. Only the defining metric condition on the open piece is needed. -/
theorem cut_dist (b c : Z) :
    letI := (W).cutMetric
    dist b c = (pantsNielsenExtensionModel M (D.openPiece j) (D.lift hfin j)).distance
      (hubbardCutClosedKernelHomeomorph M (D.openPiece j) (D.lift hfin j) b).val
      (hubbardCutClosedKernelHomeomorph M (D.openPiece j) (D.lift hfin j) c).val := by
  let := (W).cutMetric
  let P := D.openPiece j
  let s := D.lift hfin j
  let N := pantsNielsenExtensionModel M P s
  let := N.metricSpace
  let F : Z → PantsNielsenExtension M P s :=
    Subtype.val ∘ hubbardCutClosedKernelHomeomorph M P s
  have hc : Continuous F := continuous_subtype_val.comp
    (hubbardCutClosedKernelHomeomorph M P s).continuous
  obtain ⟨ho, hp⟩ := M.geodesicComplement_open_pathConnected L D.finite D.traces P
    (D.openPiece_mem hfin j)
  let E := openLiftKernelHomeomorph M P s ho hp
  have hF (a : P) : F ((W).inclusion a) = (E a).val := by
    apply HubbardCutCompletion.projection_kernel_injOn M P s W
    · exact (HubbardCutCompletion.mem_inclusion_range_iff_kernel M P s W _).mp ⟨a, rfl⟩
    · exact (E a).property
    · exact (HubbardCutCompletion.projection_eq_extension_projection M P s W _).symm.trans
        (((W).projection_inclusion a).trans
          (openLiftKernelHomeomorph_original_projection M P s ho hp a).symm)
  change dist b c = dist (F b) (F c)
  apply (W).inclusion_dense.induction_on₂ (p := fun x y => dist x y = dist (F x) (F y))
  · exact isClosed_eq continuous_dist ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
  · intro x y
    rw [hF, hF]
    have he : edist ((W).inclusion x) ((W).inclusion y) = ENNReal.ofReal
        (N.distance (E x).val (E y).val) :=
      ((W).distance_original x y).trans
        (openLiftKernel_hubbard_lengthInf_eq_distance M P s ho hp
          (M.geodesicComplement_kernel_preimage_hConvex L D.traces P (D.openPiece_mem hfin j) s) x y)
    rw [edist_dist] at he
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp he

end OriginalFiniteCutAmbient

end LowDimensionalTopology.Geometry.Surfaces
