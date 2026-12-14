/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNormalizedCopyChambers
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection

/-! Every genuine lift of the given original seam enters the whole
chamber of its literal intrinsic copy at its own projected initial foot.
The proof lifts the unchanged seam in its exact chosen-stabilizer cover
and uses actual path-lift uniqueness in the original ambient cover. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius DiscreteGroups DiscreteGroups.Action

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}

local instance seamCopyDiscAction : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance seamCopyDiscContinuous : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

set_option maxHeartbeats 800000 in
/-- The literal intrinsic point over a selected foot is exactly the
given original seam's initial point, without replacing that seam. -/
theorem OriginalFNRealization.copyPointOver_foot
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (c : Fin 2) :
    (D.copyPointOver j (D.foot (j, c)) c).2.val.val = (D.seam (j, c)).curve 0 := by
  let P := D.pants (inc.copy (j, c)).1
  let i := (inc.copy (j, c)).2
  apply P.projection_injOn_cuff i
  · exact ((P.cuffMap i).symm
      ⟨(D.foot (j, c)).val, by
        simpa only [i, Prod.eta, Equiv.symm_apply_apply] using (D.foot (j, c)).property⟩).property
  · exact D.seam_start (j, c)
  · exact (D.copyPointOver j (D.foot (j, c)) c).2.property

set_option maxHeartbeats 800000 in
/-- Any actual ambient disc-cover lift of the unchanged original seam
has its entire strict interior in the actual whole chamber of its
specified intrinsic copy at that same initial lifted foot. -/
theorem OriginalFNRealization.seam_disc_lift_mem_copyChamber
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (c : Fin 2)
    (v : C(I, extendedUnitDisc))
    (hv : ∀ t : I, M.discCover (v t) =
      (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve t))
    (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    v t ∈ (D.copyChamber j (D.foot (j, c)) (v 0) (hv 0) c).val := by
  let P := D.pants (inc.copy (j, c)).1
  let N := pantsNielsenExtensionModel M (D.component (inc.copy (j, c)).1).val P.seed
  let u := v 0
  obtain ⟨k, hk, hkC⟩ := D.copyChamber_rel j (D.foot (j, c)) u (hv 0) c
  change (fun z : extendedUnitDisc => k • z) ''
    connectedComponentIn (M.discCover ⁻¹' (D.component (inc.copy (j, c)).1).val) P.seed.val =
      (D.copyChamber j (D.foot (j, c)) u (hv 0) c).val at hkC
  have hstart : N.discCover (k⁻¹ • u) = (D.seam (j, c)).curve 0 :=
    hk.trans (D.copyPointOver_foot j c)
  let f := N.discCover_covering.liftPath (D.seam (j, c)).curve (k⁻¹ • u) hstart.symm
  have hf (a : I) : N.discCover (f a) = (D.seam (j, c)).curve a :=
    congrFun (N.discCover_covering.liftPath_lifts (D.seam (j, c)).curve
      (k⁻¹ • u) hstart.symm) a
  have hf0 : f 0 = k⁻¹ • u :=
    N.discCover_covering.liftPath_zero (D.seam (j, c)).curve (k⁻¹ • u) hstart.symm
  have hproj (z : extendedUnitDisc) : P.projection (N.discCover z) = M.discCover z := by
    rw [P.projection_eq_canonical]
    exact pantsNielsenExtensionProjection_discCover M _ P.seed z
  let w : C(I, extendedUnitDisc) := ⟨fun a => k • f a,
    (continuous_const_smul k).comp f.continuous⟩
  have hw (a : I) : M.discCover (w a) = M.discCover (v a) := by
    change M.discCover (k • f a) = _
    rw [M.discCover_smul, ← hproj, hf, hv]
  have hw0 : w 0 = v 0 := by
    change k • f 0 = u
    rw [hf0, smul_inv_smul]
  have heq : w = v := ContinuousMap.coe_injective
    (M.discCover_covering.eq_of_comp_eq w.continuous v.continuous (funext hw) 0 hw0)
  have hfK : f t ∈ connectedComponentIn
      (M.discCover ⁻¹' (D.component (inc.copy (j, c)).1).val) P.seed.val := by
    rw [← pantsNielsenExtensionModel_preimage_kernel M _ P.seed]
    change N.discCover (f t) ∈ P.kernel
    rw [hf]
    exact D.seam_interior (j, c) t ht
  have hm := mem_image_of_mem (fun z : extendedUnitDisc => k • z) hfK
  have hwmem : w t ∈ (D.copyChamber j (D.foot (j, c)) u (hv 0) c).val := hkC.le hm
  rw [heq] at hwmem
  exact hwmem

set_option maxHeartbeats 800000 in
/-- In any specified real SL coordinate, every actual original seam
lift enters the normalized actual whole chamber of its literal copy at
its own projected initial foot. -/
theorem OriginalFNRealization.normalized_seam_lift_mem_copyChamber
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (c : Fin 2)
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : C(I, ℍ))
    (hv : ∀ t : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v t) =
      (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve t))
    (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    let E : extendedUnitDisc ≃ₜ ℍ :=
      originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)
    let u := originalSLDiscCoordinate (Q⁻¹ • v 0)
    v t ∈ E '' (D.copyChamber j (D.foot (j, c)) u (hv 0) c).val := by
  let E : extendedUnitDisc ≃ₜ ℍ :=
    originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)
  let w : C(I, extendedUnitDisc) := ⟨fun a => E.symm (v a),
    E.symm.continuous.comp v.continuous⟩
  have hw (a : I) : M.discCover (w a) =
      (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve a) := by
    change M.halfPlaneCover (Q⁻¹ • v a) = _
    exact hv a
  have hm := D.seam_disc_lift_mem_copyChamber j c w hw t ht
  refine ⟨w t, hm, ?_⟩
  exact E.apply_symm_apply (v t)

end LowDimensionalTopology.Geometry.Teichmuller
