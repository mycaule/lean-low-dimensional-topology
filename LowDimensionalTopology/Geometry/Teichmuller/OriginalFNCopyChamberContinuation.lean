/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSeamCopyChamber

/-! A prescribed intrinsic copy determines the same whole chamber along
any actual lifted path on its global cuff. The cuff homeomorphism lifts
the path to the same intrinsic cuff, and original covering-path uniqueness
keeps the chosen ambient deck relation unchanged. -/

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

local instance copyContinuationDiscAction : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance copyContinuationDiscContinuous : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- A fibre point determines one entire actual chamber, independently of
the chosen original deck representative. -/
theorem OriginalFNRealization.intrinsicFiber_chamber_unique
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (u : extendedUnitDisc)
    (y : originalFNCuffIntrinsicFiber D j x) (C B : Set extendedUnitDisc)
    (hC : originalFNIntrinsicFiberChamberRel D j x u y C)
    (hB : originalFNIntrinsicFiberChamberRel D j x u y B) : C = B := by
  obtain ⟨k, hk, hkC⟩ := hC
  obtain ⟨l, hl, hlB⟩ := hB
  exact hkC.symm.trans ((M.chamber_images_eq_of_cutKernel_eq
    (D.component y.1).val (D.pants y.1).seed u k l (hk.trans hl.symm)).trans hlB)

theorem OriginalFNRealization.copyPointOver_mem_cuff
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (c : Fin 2) :
    (D.copyPointOver j x c).2.val.val ∈
      range ((D.pants (inc.copy (j, c)).1).cuff (inc.copy (j, c)).2).curve := by
  exact (((D.pants (inc.copy (j, c)).1).cuffMap (inc.copy (j, c)).2).symm
    ⟨x.val, by simpa only [Prod.eta, Equiv.symm_apply_apply] using x.property⟩).property

set_option maxHeartbeats 1200000 in
/-- Continue a literal copy along any actual ambient covering path that
stays over the same whole global cuff. The entire actual chosen chamber
is constant, and the original component and intrinsic-copy labels remain. -/
theorem OriginalFNRealization.copyChamber_eq_along_cuff_lift
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (c : Fin 2)
    (x₀ x₁ : range (D.cuff j).curve) (u₀ u₁ : extendedUnitDisc)
    (hu₀ : M.discCover u₀ = x₀.val) (hu₁ : M.discCover u₁ = x₁.val)
    (p : Path u₀ u₁) (hp : ∀ t : I, M.discCover (p t) ∈ range (D.cuff j).curve) :
    (D.copyChamber j x₀ u₀ hu₀ c).val = (D.copyChamber j x₁ u₁ hu₁ c).val := by
  let P := D.pants (inc.copy (j, c)).1
  let i := (inc.copy (j, c)).2
  let N := pantsNielsenExtensionModel M (D.component (inc.copy (j, c)).1).val P.seed
  have hindex : (inc.copy.symm ((inc.copy (j, c)).1, i)).1 = j := by
    simp only [i, Prod.eta, Equiv.symm_apply_apply]
  let q : C(I, range (D.cuff (inc.copy.symm ((inc.copy (j, c)).1, i)).1).curve) :=
    ⟨fun t => ⟨M.discCover (p t), hindex.symm ▸ hp t⟩,
      (M.discCover_covering.continuous.comp p.continuous).subtype_mk _⟩
  let b : C(I, P.Extension) := (ContinuousMap.subtypeVal (range (P.cuff i).curve)).comp
    ((ContinuousMap.ofClass (P.cuffMap i).symm).comp q)
  have hbmem (t : I) : b t ∈ range (P.cuff i).curve := ((P.cuffMap i).symm (q t)).property
  have hbproj (t : I) : P.projection (b t) = M.discCover (p t) :=
    (P.cuffMap_val i ((P.cuffMap i).symm (q t))).symm.trans
      (congrArg Subtype.val ((P.cuffMap i).apply_symm_apply (q t)))
  have hb₀ : b 0 = (D.copyPointOver j x₀ c).2.val.val := by
    apply P.projection_injOn_cuff i (hbmem 0) (D.copyPointOver_mem_cuff j x₀ c)
    exact (hbproj 0).trans ((congrArg M.discCover p.source).trans
      (hu₀.trans (D.copyPointOver j x₀ c).2.property.symm))
  have hb₁ : b 1 = (D.copyPointOver j x₁ c).2.val.val := by
    apply P.projection_injOn_cuff i (hbmem 1) (D.copyPointOver_mem_cuff j x₁ c)
    exact (hbproj 1).trans ((congrArg M.discCover p.target).trans
      (hu₁.trans (D.copyPointOver j x₁ c).2.property.symm))
  obtain ⟨k, hk, hkC⟩ := D.copyChamber_rel j x₀ u₀ hu₀ c
  have hstart : N.discCover (k⁻¹ • u₀) = b 0 := hk.trans hb₀.symm
  let f := N.discCover_covering.liftPath b (k⁻¹ • u₀) hstart.symm
  have hf (t : I) : N.discCover (f t) = b t :=
    congrFun (N.discCover_covering.liftPath_lifts b (k⁻¹ • u₀) hstart.symm) t
  have hf0 : f 0 = k⁻¹ • u₀ :=
    N.discCover_covering.liftPath_zero b (k⁻¹ • u₀) hstart.symm
  have hproj (z : extendedUnitDisc) : P.projection (N.discCover z) = M.discCover z := by
    rw [P.projection_eq_canonical]
    exact pantsNielsenExtensionProjection_discCover M _ P.seed z
  let w : C(I, extendedUnitDisc) := ⟨fun t => k • f t,
    (continuous_const_smul k).comp f.continuous⟩
  have hw (t : I) : M.discCover (w t) = M.discCover (p t) := by
    change M.discCover (k • f t) = _
    rw [M.discCover_smul, ← hproj, hf, hbproj]
  have hw0 : w 0 = p 0 := by
    change k • f 0 = p 0
    rw [hf0, smul_inv_smul, p.source]
  have heq : (w : I → extendedUnitDisc) = p :=
    M.discCover_covering.eq_of_comp_eq w.continuous p.continuous (funext hw) 0 hw0
  have hw1 : k • f 1 = u₁ := (congrFun heq 1).trans p.target
  have hend : N.discCover (k⁻¹ • u₁) = (D.copyPointOver j x₁ c).2.val.val := by
    rw [← hw1, inv_smul_smul, hf, hb₁]
  apply D.intrinsicFiber_chamber_unique j x₁ u₁ (D.copyPointOver j x₁ c)
    (D.copyChamber j x₀ u₀ hu₀ c).val (D.copyChamber j x₁ u₁ hu₁ c).val
  · exact ⟨k, hend, hkC⟩
  · exact D.copyChamber_rel j x₁ u₁ hu₁ c

end LowDimensionalTopology.Geometry.Teichmuller
