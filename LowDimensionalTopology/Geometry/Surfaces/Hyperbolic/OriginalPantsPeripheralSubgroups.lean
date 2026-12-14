/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOuterAnnulus
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsFreeGroup

/-!
# The three actual annular images in the original stabilizer

Both original annular-patch inclusions and the genuine outer-annulus inclusion
are pulled back by the same original pants homeomorphism. Monodromy of the
same restricted original cover, with explicit opposite-group inversion, sends
their whole fundamental groups to the three specified cyclic subgroups of the
same exact stabilizer. Alignment comes from the original cover's surjectivity.
Supplied hyperbolic geodesic cuff stabilizers are not yet identified here.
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

/-- Actual pullback through the original pants homeomorphism, followed by
monodromy of its literal restricted original cover and explicit inversion
of the opposite group. -/
def pantsOriginalPlanarMonodromyEquiv :
    FundamentalGroup pantsPlanarRegion pantsPlanarBasepoint ≃*
      pantsNielsenStabilizer M P z :=
  (TauCeti.FundamentalGroup.homeomorphMulEquivOfEq e hbase).symm.trans
    ((pantsOriginalLiftFundamentalGroupEquiv M P z hP u).trans
      (MulEquiv.inv' (pantsNielsenStabilizer M P z)).symm)

/-- The genuine two annular inclusion generators, in the exact original group. -/
def pantsOriginalAnnularMonodromyBasis :
    FreeGroupBasis (Fin 2) (pantsNielsenStabilizer M P z) :=
  pantsAnnularInclusionFreeBasis.map (pantsOriginalPlanarMonodromyEquiv M P z hP e u hbase)

theorem pantsOriginalAnnularMonodromyBasis_apply (i : Fin 2) :
    pantsOriginalAnnularMonodromyBasis M P z hP e u hbase i =
      pantsOriginalPlanarMonodromyEquiv M P z hP e u hbase (pantsAnnularInclusionGenerator i) := by
  change pantsOriginalPlanarMonodromyEquiv M P z hP e u hbase (pantsAnnularInclusionFreeBasis i) = _
  rw [pantsAnnularInclusionFreeBasis_apply]

/-- The actual annular-patch inclusion, pulled back by the same original
homeomorphism and sent to the exact original stabilizer by its own cover. -/
def pantsOriginalAnnularEndMonodromy (i : Fin 2) :
    FundamentalGroup (pantsAnnularPatch i) (pantsAnnularPatchBasepoint i) →*
      pantsNielsenStabilizer M P z :=
  (pantsOriginalPlanarMonodromyEquiv M P z hP e u hbase).toMonoidHom.comp
    (FundamentalGroup.map (ContinuousMap.subtypeVal (pantsAnnularPatch i)) (pantsAnnularPatchBasepoint i))

/-- The actual third annulus, with the same actual overlap spoke before the
original homeomorphism and original-cover monodromy. -/
def pantsOriginalOuterEndMonodromy :
    FundamentalGroup pantsOuterPatch pantsOuterPatchBasepoint →* pantsNielsenStabilizer M P z :=
  (pantsOriginalPlanarMonodromyEquiv M P z hP e u hbase).toMonoidHom.comp
    pantsOuterPatchInclusionAtBase

/-- Both full annular inclusion images are the specified geometric cyclic
subgroups of the exact original group. -/
theorem pantsOriginalAnnularEndMonodromy_range (i : Fin 2) :
    (pantsOriginalAnnularEndMonodromy M P z hP e u hbase i).range =
      Subgroup.zpowers (pantsOriginalAnnularMonodromyBasis M P z hP e u hbase i) := by
  change ((pantsOriginalPlanarMonodromyEquiv M P z hP e u hbase).toMonoidHom.comp
    (FundamentalGroup.map (ContinuousMap.subtypeVal (pantsAnnularPatch i)) (pantsAnnularPatchBasepoint i))).range = _
  erw [MonoidHom.range_comp, pantsAnnularPatch_inclusion_range, MonoidHom.map_zpowers]
  rw [pantsOriginalAnnularMonodromyBasis_apply]
  rfl

/-- The full actual outer-annulus image is the third peripheral cyclic subgroup
in the same original group, with the actual order inherited from the paths. -/
theorem pantsOriginalOuterEndMonodromy_range :
    (pantsOriginalOuterEndMonodromy M P z hP e u hbase).range =
      Subgroup.zpowers (pantsOriginalAnnularMonodromyBasis M P z hP e u hbase 1 *
        pantsOriginalAnnularMonodromyBasis M P z hP e u hbase 0) := by
  change ((pantsOriginalPlanarMonodromyEquiv M P z hP e u hbase).toMonoidHom.comp
    pantsOuterPatchInclusionAtBase).range = _
  rw [MonoidHom.range_comp, pantsOuterPatchInclusionAtBase_range, MonoidHom.map_zpowers, map_mul,
    pantsOriginalAnnularMonodromyBasis_apply, pantsOriginalAnnularMonodromyBasis_apply]
  rfl

/-- No aligned homeomorphism or lift is a new certificate: the original pants
homeomorphism and the surjective original restricted cover supply them, and
all three whole end-subgroup images hold simultaneously. These end subgroups
have not yet been identified with supplied geodesic cuff stabilizers. -/
theorem IsHyperbolicPairOfPants.exists_peripheral_monodromy_subgroups :
    ∃ e : P ≃ₜ pantsPlanarRegion,
    ∃ u : pantsNielsenLiftCarrier M P z,
    ∃ hbase : e (pantsOriginalLiftProjection M P z hP u) = pantsPlanarBasepoint,
      (∀ i : Fin 2, (pantsOriginalAnnularEndMonodromy M P z hP e u hbase i).range =
        Subgroup.zpowers (pantsOriginalAnnularMonodromyBasis M P z hP e u hbase i)) ∧
      (pantsOriginalOuterEndMonodromy M P z hP e u hbase).range =
        Subgroup.zpowers (pantsOriginalAnnularMonodromyBasis M P z hP e u hbase 1 *
          pantsOriginalAnnularMonodromyBasis M P z hP e u hbase 0) := by
  let e : P ≃ₜ pantsPlanarRegion := hP.2.2.1.some
  let : MulAction (pantsNielsenStabilizer M P z) (pantsNielsenLiftCarrier M P z) :=
    mobiusDomainAction (pantsOriginalLiftDomain M P z hP)
  obtain ⟨u, hu⟩ := (pantsOriginalLiftProjection_isQuotientCoveringMap M P z hP).surjective
    (e.symm pantsPlanarBasepoint)
  have hbase : e (pantsOriginalLiftProjection M P z hP u) = pantsPlanarBasepoint := by
    rw [hu, e.apply_symm_apply]
  exact ⟨e, u, hbase, pantsOriginalAnnularEndMonodromy_range M P z hP e u hbase,
    pantsOriginalOuterEndMonodromy_range M P z hP e u hbase⟩

end LowDimensionalTopology.Geometry.Surfaces
