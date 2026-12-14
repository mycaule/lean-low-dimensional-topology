/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFreeLoopPrimitivePeriod
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundarySmallLoops
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCore
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCore

/-! Actual monodromy and the actual matrix cover of a prescribed circle
map into original pants. Both are computed from the same genuine lifted
circle path on the unchanged restricted covering.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Teichmuller

/-- Every prescribed circle map into actual original pants has a full
matrix covering period equal to its exact restricted-cover monodromy.
The circle map and its actual full traversal are retained. -/
theorem originalPants_circle_exists_actual_period_and_monodromy
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)
    (hP : IsHyperbolicPairOfPants M P) (c : C(Circle, P)) :
    ∃ (a : pantsNielsenLiftCarrier M P z) (k : pantsNielsenStabilizer M P z)
      (B : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      discCayleyMobius B = k.val ∧
      (∀ u : ℍ, M.halfPlaneCover (B • u) = M.halfPlaneCover u) ∧
      LiZhongQC.Covers M.halfPlaneCover B
        (circleRepresentativeLoop ((ContinuousMap.subtypeVal P).comp c)) ∧
      ∃ δ : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a),
        (∀ t, δ t = c (Circle.expLoop t)) ∧
        pantsOriginalLiftFundamentalGroupEquiv M P z hP a
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) = MulOpposite.op k := by
  let : MulAction (pantsNielsenStabilizer M P z) (pantsNielsenLiftCarrier M P z) :=
    mobiusDomainAction (pantsOriginalLiftDomain M P z hP)
  let hp := pantsOriginalLiftProjection_isQuotientCoveringMap M P z hP
  obtain ⟨a, ha⟩ := hp.surjective (c 1)
  let δ : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a) :=
    (Circle.expLoop.map c.continuous).cast ha ha
  let k := MulOpposite.unop (pantsOriginalLiftFundamentalGroupEquiv M P z hP a
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)))
  have hmon : pantsOriginalLiftFundamentalGroupEquiv M P z hP a
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) = MulOpposite.op k :=
    (MulOpposite.op_unop _).symm
  let Γ := hp.isCoveringMap.liftPath δ a δ.source
  have hΓproj (t : I) : pantsOriginalLiftProjection M P z hP (Γ t) = δ t :=
    congrFun (hp.isCoveringMap.liftPath_lifts δ a δ.source) t
  have hΓ0 : Γ 0 = a := hp.isCoveringMap.liftPath_zero δ a δ.source
  have hΓ1 : Γ 1 = k • a := by
    have h := hp.unop_fundamentalGroupToMulOpposite_smul (e := ⟨a, rfl⟩)
      (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
    change k • a = hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ) ⟨a, rfl⟩ at h
    simpa only [IsCoveringMap.coe_monodromy_mk] using h.symm
  let kM : M.group := ⟨k.val, k.property.1⟩
  obtain ⟨B, hB, hdeck⟩ := M.exists_deck_matrix_of_disc_group kM
  let E := pantsBoundaryCoordinate
  let d : C(I, ℍ) :=
    ⟨fun t => E.symm ⟨(Γ t).val, pantsNielsenLiftCarrier_subset M P z (Γ t).property⟩,
      E.symm.continuous.comp ((continuous_subtype_val.comp Γ.continuous).subtype_mk _)⟩
  have hd (t : I) : M.halfPlaneCover (d t) = (δ t).val := by
    change M.discCover (E (E.symm _)) = _
    rw [E.apply_symm_apply]
    exact congrArg Subtype.val (hΓproj t)
  have hd1 : d 1 = B • d 0 := by
    apply E.injective
    apply Subtype.ext
    rw [← pantsBoundaryCoordinate_smul]
    change (E (E.symm ⟨(Γ 1).val, pantsNielsenLiftCarrier_subset M P z (Γ 1).property⟩)).val =
      (discCayleyMobius B).val
        (E (E.symm ⟨(Γ 0).val, pantsNielsenLiftCarrier_subset M P z (Γ 0).property⟩)).val
    rw [E.apply_symm_apply, E.apply_symm_apply]
    change (Γ 1).val = (discCayleyMobius B).val (Γ 0).val
    rw [hB, hΓ0, hΓ1]
    rfl
  let dpath : Path (d 0) (d 1) := ⟨d, rfl, rfl⟩
  refine ⟨a, k, B, hB, hdeck, ?_, δ, fun _ => rfl, hmon⟩
  refine ⟨dpath.extend, dpath.continuous_extend.continuousOn, ?_, ?_⟩
  · intro t ht
    rw [Path.extend_apply dpath ht, Path.extend_apply _ ht]
    exact hd ⟨t, ht⟩
  · simpa only [Path.extend_zero, Path.extend_one] using hd1

end LowDimensionalTopology.Geometry.Surfaces
