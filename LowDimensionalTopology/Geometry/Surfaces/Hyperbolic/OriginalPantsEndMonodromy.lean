/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsPeripheralSubgroups
public import LowDimensionalTopology.Geometry.Surfaces.Topology.QuotientCoverMonodromyBasepoint

/-!
# Actual cuff-side loops in the original peripheral cyclic subgroups

An actual loop in a real path-connected patch is based through paths in that
same patch and the actual original overlap spoke. The original pants
homeomorphism pulls this based loop back to the unchanged original pants.
Literal restricted-cover monodromy under arbitrary basepoint transport is
conjugate in the same exact stabilizer, so a loop lying in the actual end
patch produces a conjugate of its actual native holonomy in the corresponding
previously proved annular inclusion subgroup.

The simultaneous labels are physical outer/left/right, with cyclic generators
`![(b₁*b₀)⁻¹, b₀, b₁]`. The primitive-period exponent conclusion is separate;
this module does not assume a geodesic period is an end word.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)
  (hP : IsHyperbolicPairOfPants M P) (e : P ≃ₜ pantsPlanarRegion)
  (u : pantsNielsenLiftCarrier M P z)
  (hbase : e (pantsOriginalLiftProjection M P z hP u) = pantsPlanarBasepoint)

private theorem mapOfEq_fromPath
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) {y : Y} {w : Z} (h : f y = w) (γ : Path y y) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ.map f.continuous).cast h.symm h.symm)) := by
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

/-- A genuine original loop whose image lies in an actual path-connected patch
has a monodromy conjugate to an actual patch-inclusion value. The inclusion,
basepoint spoke, original homeomorphism and original cover are all retained. -/
theorem originalPants_loop_monodromy_isConj_patch_value
    (s : Set pantsPlanarRegion) (hs : IsPathConnected s) (o : s)
    (spoke : Path pantsPlanarBasepoint o.val)
    (a : pantsNielsenLiftCarrier M P z)
    (β : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a))
    (hβs : ∀ t, e (β t) ∈ s) :
    ∃ l : FundamentalGroup s o,
      IsConj
        (pantsOriginalPlanarMonodromyEquiv M P z hP e u hbase
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath spoke).symm
            (FundamentalGroup.map (ContinuousMap.subtypeVal s) o l)))
        ((MulEquiv.inv' (pantsNielsenStabilizer M P z)).symm
          (pantsOriginalLiftFundamentalGroupEquiv M P z hP a
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)))) := by
  let : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp hs
  let b : s := ⟨e (pantsOriginalLiftProjection M P z hP a), by simpa only [β.source] using hβs 0⟩
  let θ : Path o b := PathConnectedSpace.somePath o b
  let η : Path b b :=
    { toFun t := ⟨e (β t), hβs t⟩
      continuous_toFun := (e.continuous.comp β.continuous).subtype_mk _
      source' := Subtype.ext (congrArg e β.source)
      target' := Subtype.ext (congrArg e β.target) }
  let loopPatch : Path o o := θ.trans (η.trans θ.symm)
  let α : Path pantsPlanarBasepoint (e (pantsOriginalLiftProjection M P z hP a)) :=
    spoke.trans (θ.map continuous_subtype_val)
  have hu : pantsOriginalLiftProjection M P z hP u = e.symm pantsPlanarBasepoint := by
    rw [← hbase, e.symm_apply_apply]
  let αP : Path (pantsOriginalLiftProjection M P z hP u) (pantsOriginalLiftProjection M P z hP a) :=
    (α.map e.symm.continuous).cast hu (e.symm_apply_apply _).symm
  have hα (t) : e (αP t) = α t := e.apply_symm_apply _
  let ψ : Path (pantsOriginalLiftProjection M P z hP u) (pantsOriginalLiftProjection M P z hP u) :=
    αP.trans (β.trans αP.symm)
  let χ : Path pantsPlanarBasepoint pantsPlanarBasepoint :=
    α.trans ((η.map continuous_subtype_val).trans α.symm)
  have hψ : (ψ.map e.continuous).cast hbase.symm hbase.symm = χ := by
    apply Path.ext
    funext t
    change e (ψ t) = χ t
    simp only [ψ, χ, Path.trans_apply, Path.symm_apply]
    split_ifs <;> simp only [Path.map_coe, Function.comp_apply, hα, η]; rfl
  let E := TauCeti.FundamentalGroup.homeomorphMulEquivOfEq e hbase
  have hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ψ)) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath spoke).symm
        (FundamentalGroup.map (ContinuousMap.subtypeVal s) o
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loopPatch))) := by
    erw [TauCeti.FundamentalGroup.homeomorphMulEquivOfEq_apply, mapOfEq_fromPath, hψ,
      TauCeti.FundamentalGroup.map_fromPath, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk χ =
      Path.Homotopic.Quotient.mk
        (spoke.trans ((loopPatch.map continuous_subtype_val).trans spoke.symm))
    simp only [χ, α, loopPatch, Path.map_trans, Path.map_symm, Path.trans_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
  let : MulAction (pantsNielsenStabilizer M P z) (pantsNielsenLiftCarrier M P z) :=
    mobiusDomainAction (pantsOriginalLiftDomain M P z hP)
  let := hP.liftCarrier_simplyConnected M P z
  have hp := pantsOriginalLiftProjection_isQuotientCoveringMap M P z hP
  have hc := hp.fundamentalGroupToMulOpposite_basechange_isConj u a αP
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β))
  have hh := (MulEquiv.inv' (pantsNielsenStabilizer M P z)).symm.toMonoidHom.map_isConj hc
  have hbaseClass :
      (FundamentalGroup.fundamentalGroupMulEquivOfPath αP).symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ψ) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    rfl
  rw [hbaseClass] at hh
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loopPatch), ?_⟩
  have hback : E.symm ((FundamentalGroup.fundamentalGroupMulEquivOfPath spoke).symm
      (FundamentalGroup.map (ContinuousMap.subtypeVal s) o
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loopPatch)))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ψ) := by
    rw [← hE, E.symm_apply_apply]
  change IsConj
    ((MulEquiv.inv' (pantsNielsenStabilizer M P z)).symm
      (pantsOriginalLiftFundamentalGroupEquiv M P z hP u
        (E.symm ((FundamentalGroup.fundamentalGroupMulEquivOfPath spoke).symm
          (FundamentalGroup.map (ContinuousMap.subtypeVal s) o
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loopPatch))))))) _
  rw [hback]

  exact hh


private theorem conjugate_mem_of_inverse_isConj
    {G : Type*} [Group G] (S : Subgroup G) {a k : G}
    (ha : a ∈ S) (hc : IsConj a k⁻¹) : ∃ g : G, g * k * g⁻¹ ∈ S := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hc.symm
  have hh : g * k * g⁻¹ = a⁻¹ := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (fun x : G => x⁻¹) hg
  refine ⟨g, ?_⟩
  rw [hh]
  exact S.inv_mem ha

/-- A same-original-cover loop lying in either real annular patch gives a
conjugate of its actual native holonomy in the corresponding end subgroup. -/
theorem originalPants_annular_loop_monodromy_conjugate_zpowers
    (i : Fin 2) (a : pantsNielsenLiftCarrier M P z)
    (β : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a))
    (hβ : ∀ t, e (β t) ∈ pantsAnnularPatch i)
    (k : pantsNielsenStabilizer M P z)
    (hmon : pantsOriginalLiftFundamentalGroupEquiv M P z hP a
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) = MulOpposite.op k) :
    ∃ g : pantsNielsenStabilizer M P z,
      g * k * g⁻¹ ∈ Subgroup.zpowers (pantsOriginalAnnularMonodromyBasis M P z hP e u hbase i) := by
  obtain ⟨l, hc⟩ := originalPants_loop_monodromy_isConj_patch_value M P z hP e u hbase
    (pantsAnnularPatch i) (pantsAnnularPatch_isPathConnected i) (pantsAnnularPatchBasepoint i)
    (Path.refl pantsPlanarBasepoint) a β hβ
  erw [hmon, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] at hc
  change IsConj (pantsOriginalAnnularEndMonodromy M P z hP e u hbase i l) k⁻¹ at hc
  apply conjugate_mem_of_inverse_isConj _ _ hc
  rw [← pantsOriginalAnnularEndMonodromy_range M P z hP e u hbase i]
  exact ⟨l, rfl⟩

/-- The actual third annulus gives the same conclusion for the outer peripheral
word, with the same original top spoke and basepoint alignment. -/
theorem originalPants_outer_loop_monodromy_conjugate_zpowers
    (a : pantsNielsenLiftCarrier M P z)
    (β : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a))
    (hβ : ∀ t, e (β t) ∈ pantsOuterPatch)
    (k : pantsNielsenStabilizer M P z)
    (hmon : pantsOriginalLiftFundamentalGroupEquiv M P z hP a
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) = MulOpposite.op k) :
    ∃ g : pantsNielsenStabilizer M P z,
      g * k * g⁻¹ ∈ Subgroup.zpowers
        (pantsOriginalAnnularMonodromyBasis M P z hP e u hbase 1 *
          pantsOriginalAnnularMonodromyBasis M P z hP e u hbase 0) := by
  have hs : IsPathConnected pantsOuterPatch := by
    let : PathConnectedSpace pantsOuterPatch := pantsOuterPatchCircleHomotopyEquiv.symm.pathConnectedSpace
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨l, hc⟩ := originalPants_loop_monodromy_isConj_patch_value M P z hP e u hbase
    pantsOuterPatch hs pantsOuterPatchBasepoint pantsOuterTopSpoke a β hβ
  rw [hmon] at hc
  change IsConj (pantsOriginalOuterEndMonodromy M P z hP e u hbase l) k⁻¹ at hc
  apply conjugate_mem_of_inverse_isConj _ _ hc
  rw [← pantsOriginalOuterEndMonodromy_range M P z hP e u hbase]
  exact ⟨l, rfl⟩

/-- Simultaneous physical outer/left/right labels for loops in the three actual
patches, with the previously proved literal peripheral word order. -/
theorem originalPants_end_loop_monodromy_conjugate_zpowers
    (i : Fin 3) (a : pantsNielsenLiftCarrier M P z)
    (β : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a))
    (hβ : ∀ t, e (β t) ∈ ![pantsOuterPatch, pantsLeftPatch, pantsRightPatch] i)
    (k : pantsNielsenStabilizer M P z)
    (hmon : pantsOriginalLiftFundamentalGroupEquiv M P z hP a
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) = MulOpposite.op k) :
    let b := pantsOriginalAnnularMonodromyBasis M P z hP e u hbase
    ∃ g : pantsNielsenStabilizer M P z,
      g * k * g⁻¹ ∈ Subgroup.zpowers (![ (b 1 * b 0)⁻¹, b 0, b 1] i) := by
  fin_cases i
  · obtain ⟨g, hg⟩ := originalPants_outer_loop_monodromy_conjugate_zpowers M P z hP e u hbase a β hβ k hmon
    refine ⟨g, ?_⟩
    change g * k * g⁻¹ ∈ Subgroup.zpowers
      ((pantsOriginalAnnularMonodromyBasis M P z hP e u hbase 1 *
        pantsOriginalAnnularMonodromyBasis M P z hP e u hbase 0)⁻¹)
    rw [Subgroup.zpowers_inv]
    exact hg
  · exact originalPants_annular_loop_monodromy_conjugate_zpowers M P z hP e u hbase 0 a β hβ k hmon
  · exact originalPants_annular_loop_monodromy_conjugate_zpowers M P z hP e u hbase 1 a β hβ k hmon

end LowDimensionalTopology.Geometry.Surfaces
