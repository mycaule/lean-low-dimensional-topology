module
public import LowDimensionalTopology.Geometry.Teichmuller.HubbardDecomposition
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HyperbolicModelMetricCompleteness

/-!
# A complete metric on the actual closed-lift quotient

The literal Hubbard cut is the same closed kernel in the whole-disc quotient
by the exact selected-component stabilizer. Its actual quotient topology is
retained. The full model is complete, and the closed kernel inherits its metric.
This constructs the metric part without yet asserting the original-piece
length formula, which requires the actual convexity and length comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius DiscreteGroups.Action
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)


/-- Only the actual relative closed lift is embedded into the sphere. -/
def hubbardClosedLiftSphereHomeomorph :
    hubbardClosedLift M P s ≃ₜ hubbardClosedLiftSphere M P s :=
  IsEmbedding.subtypeVal.homeomorphImage (hubbardClosedLift M P s)

/-- The actual closed-lift projection into the closed kernel of the same
whole-disc exact-stabilizer quotient. -/
def hubbardClosedLiftToKernel : C(hubbardClosedLift M P s, closure (pantsNielsenKernel M P s)) where
  toFun z := ⟨(pantsNielsenExtensionModel M P s).discCover z.val,
    (pantsNielsenExtensionModel_image_closure_component M P s).subset ⟨z.val, z.property, rfl⟩⟩
  continuous_toFun := by
    exact ((pantsNielsenExtensionModel M P s).discCover_covering.continuous.comp
      continuous_subtype_val).subtype_mk _

theorem hubbardClosedLiftToKernel_isQuotientMap :
    IsQuotientMap (hubbardClosedLiftToKernel M P s) := by
  let e : hubbardClosedLift M P s ≃ₜ
      (pantsNielsenExtensionModel M P s).discCover ⁻¹' closure (pantsNielsenKernel M P s) :=
    Homeomorph.setCongr (pantsNielsenExtensionModel_preimage_closure_kernel M P s).symm
  let q : (pantsNielsenExtensionModel M P s).discCover ⁻¹' closure (pantsNielsenKernel M P s) →
      closure (pantsNielsenKernel M P s) :=
    fun z => ⟨(pantsNielsenExtensionModel M P s).discCover z.val, z.property⟩
  have hq : IsCoveringMap q :=
    (pantsNielsenExtensionModel M P s).discCover_covering.restrictPreimage
      (closure (pantsNielsenKernel M P s))
  have hqs : Function.Surjective q := by
    intro y
    obtain ⟨z, hz⟩ := (pantsNielsenExtensionModel M P s).discCover_surjective y.val
    exact ⟨⟨z, show (pantsNielsenExtensionModel M P s).discCover z ∈
      closure (pantsNielsenKernel M P s) from hz.symm ▸ y.property⟩, Subtype.ext hz⟩
  change IsQuotientMap (q ∘ e)
  exact (hq.isQuotientMap hqs).comp e.isQuotientMap

def hubbardClosedSphereToKernel : C(hubbardClosedLiftSphere M P s, closure (pantsNielsenKernel M P s)) :=
  (hubbardClosedLiftToKernel M P s).comp
    (ContinuousMap.ofClass (hubbardClosedLiftSphereHomeomorph M P s).symm)

theorem hubbardClosedSphereToKernel_isQuotientMap :
    IsQuotientMap (hubbardClosedSphereToKernel M P s) :=
  (hubbardClosedLiftToKernel_isQuotientMap M P s).comp
    (hubbardClosedLiftSphereHomeomorph M P s).symm.isQuotientMap

/-- Equality in the actual stabilizer quotient is exactly the original
restricted orbit relation on the same closed sphere carrier. -/
theorem hubbardClosedSphereToKernel_fiber (z w : hubbardClosedLiftSphere M P s) :
    restrictedOrbitRel (pantsNielsenStabilizer M P s) ExtendedComplex
      (hubbardClosedLiftSphere M P s) z w ↔
        hubbardClosedSphereToKernel M P s z = hubbardClosedSphereToKernel M P s w := by
  let e := hubbardClosedLiftSphereHomeomorph M P s
  have hz : (e.symm z).val.val = z.val := congrArg Subtype.val (e.apply_symm_apply z)
  have hw : (e.symm w).val.val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
  constructor
  · rintro ⟨g, hg⟩
    apply Subtype.ext
    apply Quotient.sound
    refine ⟨g, ?_⟩
    apply Subtype.ext
    change g.val • (e.symm w).val.val = (e.symm z).val.val
    rw [hz, hw]
    exact hg
  · intro he
    have he' := congrArg Subtype.val he
    obtain ⟨g, hg⟩ := Quotient.exact he'
    refine ⟨g, ?_⟩
    have h := congrArg Subtype.val hg
    change g.val • (e.symm w).val.val = (e.symm z).val.val at h
    change g.val • w.val = z.val
    simpa only [hz, hw] using h

/-- The literal Hubbard cut, including distinct retained cut sides, is the
actual closed kernel in the exact-stabilizer surface. -/
def hubbardCutClosedKernelHomeomorph : HubbardCut M P s ≃ₜ closure (pantsNielsenKernel M P s) :=
  (Homeomorph.Quotient.congrRight (hubbardClosedSphereToKernel_fiber M P s)).trans
    (hubbardClosedSphereToKernel_isQuotientMap M P s).homeomorph

theorem hubbardCutClosedKernelHomeomorph_projection (z : hubbardClosedLift M P s) :
    (hubbardCutClosedKernelHomeomorph M P s (hubbardCutProjection M P s z)).val =
      (pantsNielsenExtensionModel M P s).discCover z.val := by
  change (pantsNielsenExtensionModel M P s).discCover ((hubbardClosedLiftSphereHomeomorph M P s).symm
    ((hubbardClosedLiftSphereHomeomorph M P s) z)).val = _
  rw [Homeomorph.symm_apply_apply]

/-- Pull back the actual full model metric on its closed kernel. -/
@[instance_reducible]
def hubbardCutClosedMetric : MetricSpace (HubbardCut M P s) :=
  letI := (pantsNielsenExtensionModel M P s).metricSpace
  (hubbardCutClosedKernelHomeomorph M P s).isEmbedding.comapMetricSpace _

theorem hubbardCutClosedMetric_topology :
    (hubbardCutClosedMetric M P s).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (HubbardCut M P s)) := rfl

theorem hubbardCutClosedMetric_complete :
    @CompleteSpace (HubbardCut M P s) (hubbardCutClosedMetric M P s).toUniformSpace := by
  let := (pantsNielsenExtensionModel M P s).metricSpace
  let := (pantsNielsenExtensionModel M P s).completeSpace_metricSpace
  let : CompleteSpace (closure (pantsNielsenKernel M P s)) := isClosed_closure.completeSpace_coe
  let := hubbardCutClosedMetric M P s
  let e := hubbardCutClosedKernelHomeomorph M P s
  have he : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  exact he.isUniformInducing.completeSpace (by rw [e.surjective.range_eq]; exact isComplete_univ)

end LowDimensionalTopology.Geometry.Surfaces
