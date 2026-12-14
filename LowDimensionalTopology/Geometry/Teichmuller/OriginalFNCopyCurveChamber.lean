/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCopyChamberContinuation

/-! Any actual continuous intrinsic curve starting on a specified cuff
and immediately lying in its own kernel lifts into the whole chamber of
that literal copy. No geodesic, shortest-arc or differentiability input is
needed. This also applies to the actual image of a seam under a marked
closed-kernel correspondence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius DiscreteGroups DiscreteGroups.Action

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}

local instance copyCurveDiscAction : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance copyCurveDiscContinuous : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- Equality of the specified original lift gives equality of the same
literal actual copy chamber; covering-equality proofs have no effect. -/
theorem OriginalFNRealization.copyChamber_congr_lift
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (u v : extendedUnitDisc)
    (hu : M.discCover u = x.val) (hv : M.discCover v = x.val)
    (c : Fin 2) (heq : u = v) :
    (D.copyChamber j x u hu c).val = (D.copyChamber j x v hv c).val := by
  cases heq
  rfl

set_option maxHeartbeats 1000000 in
/-- An arbitrary genuine intrinsic curve entering the kernel from a
specified cuff lifts into its actual whole copy chamber. The original
curve, actual covering lift and actual cuff label are unchanged. -/
theorem OriginalFNRealization.intrinsic_curve_disc_lift_mem_copyChamber
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (c : Fin 2)
    (p : C(I, (D.pants (inc.copy (j, c)).1).Extension))
    (hp0 : p 0 ∈ range ((D.pants (inc.copy (j, c)).1).cuff (inc.copy (j, c)).2).curve)
    (hpint : ∀ t ∈ Ioo (0 : I) 1, p t ∈ (D.pants (inc.copy (j, c)).1).kernel)
    (x : range (D.cuff j).curve)
    (hpx : (D.pants (inc.copy (j, c)).1).projection (p 0) = x.val)
    (v : C(I, extendedUnitDisc))
    (hv : ∀ t : I, M.discCover (v t) = (D.pants (inc.copy (j, c)).1).projection (p t))
    (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    v t ∈ (D.copyChamber j x (v 0) ((hv 0).trans hpx) c).val := by
  let P := D.pants (inc.copy (j, c)).1
  let N := pantsNielsenExtensionModel M (D.component (inc.copy (j, c)).1).val P.seed
  have hpoint : (D.copyPointOver j x c).2.val.val = p 0 := by
    apply P.projection_injOn_cuff (inc.copy (j, c)).2 (D.copyPointOver_mem_cuff j x c) hp0
    exact (D.copyPointOver j x c).2.property.trans hpx.symm
  let u := v 0
  let hu := (hv 0).trans hpx
  obtain ⟨k, hk, hkC⟩ := D.copyChamber_rel j x u hu c
  change (fun z : extendedUnitDisc => k • z) ''
    connectedComponentIn (M.discCover ⁻¹' (D.component (inc.copy (j, c)).1).val) P.seed.val =
      (D.copyChamber j x u hu c).val at hkC
  have hstart : N.discCover (k⁻¹ • u) = p 0 := hk.trans hpoint
  let f := N.discCover_covering.liftPath p (k⁻¹ • u) hstart.symm
  have hf (a : I) : N.discCover (f a) = p a :=
    congrFun (N.discCover_covering.liftPath_lifts p (k⁻¹ • u) hstart.symm) a
  have hf0 : f 0 = k⁻¹ • u := N.discCover_covering.liftPath_zero p (k⁻¹ • u) hstart.symm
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
    exact hpint t ht
  have hm : w t ∈ (D.copyChamber j x u hu c).val :=
    hkC.le (mem_image_of_mem (fun z : extendedUnitDisc => k • z) hfK)
  rw [heq] at hm
  exact hm

end LowDimensionalTopology.Geometry.Teichmuller
