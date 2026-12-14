module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerFoldEquivariance
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexLengthMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HyperbolicModelMetricCompleteness

/-!
# The original Hubbard length and complete metric contracts

The given original S metric agrees with the BV length infimum inside the
actual constructed region, by its actual convex full lift and native C1
curve witnesses. The whole same stabilizer model metric has the prescribed
BV length formula and is genuinely complete. These are the original metric
contracts, with no replacement metric or length certificate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalBorderedHyperbolicInput U A)

/-- The original supplied distance is exactly the prescribed BV length
infimum within the actual included original region. -/
theorem OriginalBorderedHyperbolicInput.stabilizerOriginal_hubbard_distance (s t : S) :
    (letI := input.metric; edist s t) =
      hubbardPieceLengthInf input.stabilizerModel
        (input.stabilizerModel.discCover '' input.stabilizerRegion)
        (input.stabilizerOriginal s) (input.stabilizerOriginal t) := by
  let := input.metric.replaceTopology input.topology_eq
  have hQ : HConvex (input.stabilizerModel.halfPlaneCover ⁻¹'
      (input.stabilizerModel.discCover '' input.stabilizerRegion)) := by
    rw [input.stabilizerRegion_image, input.stabilizerHalfPlane_preimage]
    exact input.doubleOriginalLift_hConvex
  have hlen := input.stabilizerModel.hubbardPieceLengthInf_eq_distance_of_hConvex_preimage
    (input.stabilizerModel.discCover '' input.stabilizerRegion) hQ
    (input.stabilizerOriginal s) (input.stabilizerOriginal t)
  have hdist := input.stabilizerInclusion_distance s t
  change input.stabilizerModel.distance (input.stabilizerOriginal s).val
    (input.stabilizerOriginal t).val = dist s t at hdist
  change edist s t = _
  rw [edist_dist]
  exact (congrArg ENNReal.ofReal hdist).symm.trans hlen.symm

/-- The whole-surface metric has the prescribed original-atlas
Hubbard length formula on all points of the actual stabilizer surface. -/
theorem OriginalBorderedHyperbolicInput.stabilizerWhole_hubbard_distance
    (y z : input.stabilizerSurface) :
    letI := input.stabilizerModel.metricSpace
    edist y z = hubbardPieceLengthInf input.stabilizerModel univ ⟨y, mem_univ y⟩ ⟨z, mem_univ z⟩ := by
  let := input.stabilizerModel.metricSpace
  rw [edist_dist]
  exact (input.stabilizerModel.hubbardPieceLengthInf_univ_eq_distance y z).symm

/-- Completeness is proved for the actual whole stabilizer model metric. -/
theorem OriginalBorderedHyperbolicInput.stabilizerMetric_complete :
    letI := input.stabilizerModel.metricSpace
    CompleteSpace input.stabilizerSurface :=
  input.stabilizerModel.completeSpace_metricSpace

end LowDimensionalTopology.Geometry.Surfaces
