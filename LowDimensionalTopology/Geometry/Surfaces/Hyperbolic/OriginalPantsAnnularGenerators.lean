/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsAnnularGenerators
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsFreeGroup
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped unitInterval

private theorem fundamentalGroup_mapOfEq_fromPath
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (γ : Path x x) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ.map f.continuous).cast h.symm h.symm)) := by
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- Two genuine winding-one annular loops in the unchanged original pants
produce a free basis of the exact original selected-lift stabilizer. The
opposite in monodromy is removed explicitly by inversion. This does not yet
identify those annular loops with supplied geodesic frontier cuffs. -/
theorem IsHyperbolicPairOfPants.exists_annular_monodromy_basis
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsHyperbolicPairOfPants M P)
    (z : M.discCover ⁻¹' P) :
    ∃ e : P ≃ₜ pantsPlanarRegion,
      ∃ u : pantsNielsenLiftCarrier M P z,
      e (pantsOriginalLiftProjection M P z hP u) = pantsPlanarBasepoint ∧
      ∃ b : FreeGroupBasis (Fin 2) (pantsNielsenStabilizer M P z),
        ∀ i : Fin 2,
          ∃ γpatch : Path (pantsAnnularPatchBasepoint i) (pantsAnnularPatchBasepoint i),
          ∃ γ : Path (pantsOriginalLiftProjection M P z hP u) (pantsOriginalLiftProjection M P z hP u),
            Circle.degree (γpatch.map (pantsAnnularPatchCircleHomotopyEquiv i).toFun.continuous) = 1 ∧
            (∀ t : I, γ t = e.symm (γpatch t).val) ∧
            b i = (MulEquiv.inv' (pantsNielsenStabilizer M P z)).symm
              (pantsOriginalLiftFundamentalGroupEquiv M P z hP u
                (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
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
  refine ⟨e, u, hbase, b, ?_⟩
  intro i
  obtain ⟨γpatch, hγpatch, hdegree⟩ := pantsAnnularPatchPositiveClass_exists_loop i
  let γ₀ : Path (e.symm pantsPlanarBasepoint) (e.symm pantsPlanarBasepoint) :=
    γpatch.map (e.symm.continuous.comp continuous_subtype_val)
  let γ : Path (pantsOriginalLiftProjection M P z hP u) (pantsOriginalLiftProjection M P z hP u) :=
    γ₀.cast hu hu
  have hpoint (t : I) : γ t = e.symm (γpatch t).val := rfl
  have hloop : (γ.map e.continuous).cast hbase.symm hbase.symm =
      γpatch.map (continuous_subtype_val : Continuous (Subtype.val : pantsAnnularPatch i → pantsPlanarRegion)) := by
    apply Path.ext
    funext t
    change e (e.symm (γpatch t).val) = (γpatch t).val
    exact e.apply_symm_apply _
  have hEclass : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      pantsAnnularInclusionGenerator i := by
    rw [TauCeti.FundamentalGroup.homeomorphMulEquivOfEq_apply,
      fundamentalGroup_mapOfEq_fromPath, hloop]
    unfold pantsAnnularInclusionGenerator
    rw [← hγpatch, TauCeti.FundamentalGroup.map_fromPath]
    rfl
  have hback : E.symm (pantsAnnularInclusionGenerator i) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
    E.injective ((E.apply_symm_apply _).trans hEclass.symm)
  refine ⟨γpatch, γ, hdegree, hpoint, ?_⟩
  change G (pantsAnnularInclusionFreeBasis i) = K (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  rw [pantsAnnularInclusionFreeBasis_apply]
  change K (E.symm (pantsAnnularInclusionGenerator i)) = _
  rw [hback]

end LowDimensionalTopology.Geometry.Surfaces
