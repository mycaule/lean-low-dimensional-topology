module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftCovering
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsFundamentalGroup
public import Mathlib.Algebra.Group.Equiv.Opposite

/-! Rank-two freeness of the exact original chosen-lift stabilizer.
The topological pants model is used only through the given homeomorphism;
monodromy belongs to the literal restricted original covering. This does not
yet identify a free basis with the three geometric peripheral cuff words. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X)

/-- Every actual pants in the original definition has free fundamental group of rank two. -/
def IsHyperbolicPairOfPants.fundamentalGroupEquiv
    (hP : IsHyperbolicPairOfPants M P) (p : P) : FundamentalGroup P p ≃* FreeGroup (Fin 2) :=
  (TauCeti.FundamentalGroup.homeomorphMulEquiv hP.2.2.1.some p).trans
    (pantsPlanarFundamentalGroupEquivAt (hP.2.2.1.some p))

/-- The exact original component stabilizer is free on two generators.
The opposite from monodromy is removed by group inversion, explicitly. -/
def pantsNielsenStabilizerFreeGroupEquiv (hP : IsHyperbolicPairOfPants M P)
    (z : M.discCover ⁻¹' P) : FreeGroup (Fin 2) ≃* pantsNielsenStabilizer M P z := by
  let u : pantsNielsenLiftCarrier M P z :=
    ⟨z.val.val, z.val, mem_connectedComponentIn z.property, rfl⟩
  exact ((hP.fundamentalGroupEquiv M P (pantsOriginalLiftProjection M P z hP u)).symm.trans
    (pantsOriginalLiftFundamentalGroupEquiv M P z hP u)).trans
      (MulEquiv.inv' (pantsNielsenStabilizer M P z)).symm

/-- Freeness is a theorem about the original stabilizer, not an added normalization hypothesis. -/
theorem pantsNielsenStabilizer_isFreeGroup (hP : IsHyperbolicPairOfPants M P)
    (z : M.discCover ⁻¹' P) : IsFreeGroup (pantsNielsenStabilizer M P z) :=
  (FreeGroupBasis.ofRepr (pantsNielsenStabilizerFreeGroupEquiv M P hP z).symm).isFreeGroup

end LowDimensionalTopology.Geometry.Surfaces
