/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOuterPeripheral
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsFreeGroup

/-!
# Actual peripheral-loop monodromies of every original pants

The same original homeomorphism pulls the actual two annular loops and the
negative outer circle back to the original pants. Monodromy of the literal
restricted original cover gives a three-word relation in its exact stabilizer.
The opposite-group convention is explicit: the first two inverse native
monodromies form the actual annular free basis, while the three native
monodromies in left/right/negative-outer order multiply to one.

Identifying these topological ends with supplied geodesic cuffs, including
coherent primitive period directions, remains separate.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- The actual left, right and negatively oriented outer loops of the original
planar pants. This labels actual paths, not three abstract free-group elements. -/
def pantsPlanarPeripheralLoop (i : Fin 3) : Path pantsPlanarBasepoint pantsPlanarBasepoint :=
  ![pantsLeftBasedLoop, pantsRightBasedLoop, pantsOuterBasedLoop.symm] i

private theorem fundamentalGroup_mapOfEq_fromPath
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (γ : Path x x) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ.map f.continuous).cast h.symm h.symm)) := by
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

/-- Every original pants has actual annular and outer peripheral loops whose
literal original-cover monodromies satisfy the oriented three-word relation.
The first two inverse monodromies form a free basis of the exact selected-lift
stabilizer. Identifying these ends with supplied geodesic cuffs is separate. -/
theorem IsHyperbolicPairOfPants.exists_peripheral_monodromy_words
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsHyperbolicPairOfPants M P)
    (z : M.discCover ⁻¹' P) :
    ∃ e : P ≃ₜ pantsPlanarRegion,
      ∃ u : pantsNielsenLiftCarrier M P z,
      e (pantsOriginalLiftProjection M P z hP u) = pantsPlanarBasepoint ∧
      ∃ b : FreeGroupBasis (Fin 2) (pantsNielsenStabilizer M P z),
      ∃ γ : Fin 3 → Path (pantsOriginalLiftProjection M P z hP u)
          (pantsOriginalLiftProjection M P z hP u),
        (∀ i t, e (γ i t) = pantsPlanarPeripheralLoop i t) ∧
        (∀ i : Fin 2,
          b i = (MulEquiv.inv' (pantsNielsenStabilizer M P z)).symm
            (pantsOriginalLiftFundamentalGroupEquiv M P z hP u
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i.castSucc))))) ∧
        let hol := fun i : Fin 3 => MulOpposite.unop
          (pantsOriginalLiftFundamentalGroupEquiv M P z hP u
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))))
        hol 0 * hol 1 * hol 2 = 1 := by
  let e : P ≃ₜ pantsPlanarRegion := hP.2.2.1.some
  let : MulAction (pantsNielsenStabilizer M P z) (pantsNielsenLiftCarrier M P z) :=
    mobiusDomainAction (pantsOriginalLiftDomain M P z hP)
  obtain ⟨u, hu⟩ := (pantsOriginalLiftProjection_isQuotientCoveringMap M P z hP).surjective
    (e.symm pantsPlanarBasepoint)
  have hbase : e (pantsOriginalLiftProjection M P z hP u) = pantsPlanarBasepoint := by
    rw [hu, e.apply_symm_apply]
  let E := TauCeti.FundamentalGroup.homeomorphMulEquivOfEq e hbase
  let K := (pantsOriginalLiftFundamentalGroupEquiv M P z hP u).trans
    (MulEquiv.inv' (pantsNielsenStabilizer M P z)).symm
  let G := E.symm.trans K
  let b := pantsAnnularInclusionFreeBasis.map G
  let γ : Fin 3 → Path (pantsOriginalLiftProjection M P z hP u)
      (pantsOriginalLiftProjection M P z hP u) :=
    fun i => ((pantsPlanarPeripheralLoop i).map e.symm.continuous).cast hu hu
  have hpoint (i : Fin 3) (t : I) : e (γ i t) = pantsPlanarPeripheralLoop i t := by
    exact e.apply_symm_apply _
  have hloop (i : Fin 3) : ((γ i).map e.continuous).cast hbase.symm hbase.symm =
      pantsPlanarPeripheralLoop i := by
    apply Path.ext
    funext t
    exact hpoint i t
  let a := fun i => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))
  have hE (i : Fin 3) : E (a i) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (pantsPlanarPeripheralLoop i)) := by
    rw [TauCeti.FundamentalGroup.homeomorphMulEquivOfEq_apply,
      fundamentalGroup_mapOfEq_fromPath, hloop]
  have hEin (i : Fin 2) : E (a i.castSucc) = pantsAnnularInclusionGenerator i := by
    rw [hE]
    fin_cases i
    · exact pantsPeripheralLoops_classes.1
    · exact pantsPeripheralLoops_classes.2
  have hb (i : Fin 2) : b i = K (a i.castSucc) := by
    change G (pantsAnnularInclusionFreeBasis i) = K (a i.castSucc)
    rw [pantsAnnularInclusionFreeBasis_apply]
    change K (E.symm (pantsAnnularInclusionGenerator i)) = _
    rw [← hEin, E.symm_apply_apply]
  have hrelation : a 2 = (a 1 * a 0)⁻¹ := by
    apply E.injective
    rw [map_inv, map_mul, hE, hE, hE]
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsOuterBasedLoop.symm) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsRightBasedLoop) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLeftBasedLoop))⁻¹
    rw [pantsPeripheralLoops_classes.1, pantsPeripheralLoops_classes.2]
    exact pantsOuterBasedLoop_inverse_class
  refine ⟨e, u, hbase, b, γ, hpoint, hb, ?_⟩
  change MulOpposite.unop (pantsOriginalLiftFundamentalGroupEquiv M P z hP u (a 0)) *
    MulOpposite.unop (pantsOriginalLiftFundamentalGroupEquiv M P z hP u (a 1)) *
    MulOpposite.unop (pantsOriginalLiftFundamentalGroupEquiv M P z hP u (a 2)) = 1
  rw [hrelation, map_inv, map_mul, MulOpposite.unop_inv, MulOpposite.unop_mul,
    mul_inv_cancel]

end LowDimensionalTopology.Geometry.Surfaces
