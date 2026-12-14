module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutBoundary
public import Mathlib.Topology.MetricSpace.Completion

/-!
# The genuine uniform completion of an actual Hubbard cut

The actual open inclusion pulls the complete cut metric back to the same
original piece, retaining its topology. Mathlib's genuine Completion.extension
is isometric; its range is dense and closed, hence it is surjective. The
resulting isometry commutes with the canonical inclusion. Identification
with the original path-length infimum is kept as a separate mathematical
obligation, rather than postulated in this construction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology UniformSpace
namespace LowDimensionalTopology.Unproved.Teichmuller
open Geometry.Surfaces

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R} {P : Set X} {s : M.discCover ⁻¹' P}

namespace HubbardCutCompletion
variable (W : HubbardCutCompletion M P s)

/-- The actual cut metric with precisely the original literal quotient topology. -/
@[instance_reducible] def cutMetric : MetricSpace (HubbardCut M P s) :=
  W.metric.replaceTopology W.topology_eq.symm

set_option backward.isDefEq.respectTransparency false in
theorem cutMetric_complete : @CompleteSpace (HubbardCut M P s) W.cutMetric.toUniformSpace := by
  have he : W.cutMetric.toUniformSpace = W.metric.toUniformSpace := UniformSpace.ext rfl
  exact he.symm ▸ W.complete

/-- Pull back the actual complete cut metric along its proved open embedding.
Its topology is the original topology on the same open piece. -/
@[instance_reducible] def openMetric : MetricSpace P :=
  letI := W.cutMetric
  W.inclusion_open.isEmbedding.comapMetricSpace W.inclusion

set_option backward.isDefEq.respectTransparency false in
theorem openMetric_topology :
    W.openMetric.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace P) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of the same open piece is genuinely isometric. -/
theorem inclusion_isometry :
    letI := W.cutMetric
    letI := W.openMetric
    Isometry W.inclusion := by
  let := W.cutMetric
  let := W.openMetric
  exact Isometry.of_dist_eq (fun _ _ => rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The literal cut is isometric to the genuine uniform completion of its
own original open piece, with the actual pulled-back metric. -/
def uniformCompletionIsometry :
    letI := W.cutMetric
    letI := W.openMetric
    Completion P ≃ᵢ HubbardCut M P s := by
  letI := W.cutMetric
  letI := W.openMetric
  let : CompleteSpace (HubbardCut M P s) := W.cutMetric_complete
  have hi : Isometry W.inclusion := W.inclusion_isometry
  have he : Isometry (Completion.extension W.inclusion) := hi.completion_extension
  have hd : DenseRange (Completion.extension W.inclusion) := by
    apply W.inclusion_dense.mono
    rintro a ⟨x, rfl⟩
    exact ⟨(x : Completion P), Completion.extension_coe hi.uniformContinuous x⟩
  have hs : Function.Surjective (Completion.extension W.inclusion) := by
    intro a
    have ha := hd a
    rw [he.isClosedEmbedding.isClosed_range.closure_eq] at ha
    exact ha
  exact { Equiv.ofBijective (Completion.extension W.inclusion) ⟨he.injective, hs⟩ with
    isometry_toFun := he }

set_option backward.isDefEq.respectTransparency false in
/-- The isometry commutes with the canonical original-piece inclusion. -/
theorem uniformCompletionIsometry_coe (a : P) :
    letI := W.cutMetric
    letI := W.openMetric
    W.uniformCompletionIsometry (a : Completion P) = W.inclusion a := by
  let := W.cutMetric
  let := W.openMetric
  exact Completion.extension_coe W.inclusion_isometry.uniformContinuous a

end HubbardCutCompletion
end LowDimensionalTopology.Unproved.Teichmuller
