/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsFundamentalGroup
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Genuine winding-one annular generators in the original planar pants

The positive winding-one class in each actual annular patch is mapped by the
actual inclusion into the planar pants. The existing full van Kampen map
identifies those very two classes with the free basis; actual loop
representatives have degree one under the genuine circle retractions. The
whole image of each patch fundamental group is its specified cyclic subgroup.

The homotopy-equivalence, circle and van Kampen interfaces come from the
vendored Tau Ceti modules, whose authors and Apache 2.0 licenses are retained
in those files. This does not yet identify the three supplied geodesic cuffs
or prove the outer peripheral word relation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped unitInterval

private theorem pi1_fundamentalGroup_map
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (a : HomotopyGroup (Fin 1) X x) :
    HomotopyGroup.pi1MulEquivFundamentalGroup (HomotopyGroup.map f rfl a) =
      FundamentalGroup.map f x (HomotopyGroup.pi1MulEquivFundamentalGroup a) := by
  simpa only [HomotopyGroup.pi1MulEquivFundamentalGroup,
    MulEquiv.coe_mk, FundamentalGroup.mapOfEq_rfl] using
      HomotopyGroup.pi1EquivFundamentalGroup_map f rfl a

/-- The actual forward-map computation, through the original pi1 equivalence. -/
theorem ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_eq_map_apply
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) (a : FundamentalGroup X x) :
    e.fundamentalGroupMulEquiv x a = FundamentalGroup.map e.toFun x a := by
  rw [e.fundamentalGroupMulEquiv_apply, pi1_fundamentalGroup_map, MulEquiv.apply_symm_apply]

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The same genuine common basepoint in each of the two actual annular patches. -/
def pantsAnnularPatchBasepoint (i : Fin 2) : pantsAnnularPatch i :=
  ⟨pantsPlanarBasepoint, pantsAnnularPatch_contains_overlap i pantsPlanarBasepoint_mem_overlap⟩

/-- Winding is computed by the actual radial circle retraction of this patch. -/
def pantsAnnularPatchWindingEquiv (i : Fin 2) :
    FundamentalGroup (pantsAnnularPatch i) (pantsAnnularPatchBasepoint i) ≃* Multiplicative ℤ :=
  ((pantsAnnularPatchCircleHomotopyEquiv i).fundamentalGroupMulEquiv (pantsAnnularPatchBasepoint i)).trans
    (Circle.fundamentalGroupMulEquiv _)

/-- The positive winding-one class in the same actual annular patch. -/
def pantsAnnularPatchPositiveClass (i : Fin 2) :
    FundamentalGroup (pantsAnnularPatch i) (pantsAnnularPatchBasepoint i) :=
  (pantsAnnularPatchWindingEquiv i).symm (Multiplicative.ofAdd (1 : ℤ))

/-- Its actual image under the inclusion of the same patch into the original planar pants. -/
def pantsAnnularInclusionGenerator (i : Fin 2) :
    FundamentalGroup pantsPlanarRegion pantsPlanarBasepoint :=
  FundamentalGroup.map (ContinuousMap.subtypeVal (pantsAnnularPatch i))
    (pantsAnnularPatchBasepoint i) (pantsAnnularPatchPositiveClass i)

/-- This annular class really maps to positive winding one through the actual
circle retraction, not just through an abstract rank-two basis. -/
theorem pantsAnnularPatchPositiveClass_winding (i : Fin 2) :
    Circle.fundamentalGroupMulEquiv
      ((pantsAnnularPatchCircleHomotopyEquiv i).toFun (pantsAnnularPatchBasepoint i))
      (FundamentalGroup.map (pantsAnnularPatchCircleHomotopyEquiv i).toFun
        (pantsAnnularPatchBasepoint i) (pantsAnnularPatchPositiveClass i)) =
      Multiplicative.ofAdd (1 : ℤ) := by
  rw [← ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_eq_map_apply]
  exact (pantsAnnularPatchWindingEquiv i).apply_symm_apply _

/-- The positive annular class has an actual loop representative inside the
same patch whose actual circle image has degree one. -/
theorem pantsAnnularPatchPositiveClass_exists_loop (i : Fin 2) :
    ∃ γ : Path (pantsAnnularPatchBasepoint i) (pantsAnnularPatchBasepoint i),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = pantsAnnularPatchPositiveClass i ∧
      Circle.degree (γ.map (pantsAnnularPatchCircleHomotopyEquiv i).toFun.continuous) = 1 := by
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (pantsAnnularPatchPositiveClass i).toPath
  have hg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = pantsAnnularPatchPositiveClass i := by
    apply CategoryTheory.End.ext
    exact hγ
  refine ⟨γ, hg, ?_⟩
  have hh := pantsAnnularPatchPositiveClass_winding i
  rw [← hg, TauCeti.FundamentalGroup.map_fromPath, Circle.fundamentalGroupMulEquiv_fromPath] at hh
  exact congrArg Multiplicative.toAdd hh

/-- The genuine annulus inclusion classes are precisely the canonical free
basis produced by the actual two-patch van Kampen computation. -/
theorem pantsPlanarFundamentalGroupEquiv_annularInclusionGenerator (i : Fin 2) :
    pantsPlanarFundamentalGroupEquiv (pantsAnnularInclusionGenerator i) = FreeGroup.of i := by
  have hvk : pantsPlanarVanKampenEquiv (Monoid.CoprodI.of (pantsAnnularPatchPositiveClass i)) =
      pantsAnnularInclusionGenerator i := by
    unfold pantsPlanarVanKampenEquiv
    rw [TauCeti.vanKampenWideEquiv_apply]
    erw [TauCeti.vanKampenWideLift_of]
    rfl
  rw [← hvk]
  unfold pantsPlanarFundamentalGroupEquiv
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply]
  erw [MulEquiv.coprodICongr_apply_of]
  have hfactor : (((pantsAnnularPatchCircleHomotopyEquiv i).fundamentalGroupMulEquiv
      (pantsAnnularPatchBasepoint i)).trans
      ((Circle.fundamentalGroupMulEquiv _).trans FreeGroup.mulEquivIntOfUnique.symm))
        (pantsAnnularPatchPositiveClass i) = FreeGroup.of Unit.unit := by
    change FreeGroup.mulEquivIntOfUnique.symm
      (pantsAnnularPatchWindingEquiv i (pantsAnnularPatchPositiveClass i)) = _
    rw [show pantsAnnularPatchWindingEquiv i (pantsAnnularPatchPositiveClass i) =
      Multiplicative.ofAdd (1 : ℤ) from (pantsAnnularPatchWindingEquiv i).apply_symm_apply _]
    simp [FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
  erw [hfactor]
  simp [freeGroupEquivCoprodI]

/-- The actual annular inclusion classes form a free basis. Their geometric
winding-one construction was identified with this representation above. -/
def pantsAnnularInclusionFreeBasis :
    FreeGroupBasis (Fin 2) (FundamentalGroup pantsPlanarRegion pantsPlanarBasepoint) :=
  FreeGroupBasis.ofRepr pantsPlanarFundamentalGroupEquiv

@[simp]
theorem pantsAnnularInclusionFreeBasis_apply (i : Fin 2) :
    pantsAnnularInclusionFreeBasis i = pantsAnnularInclusionGenerator i := by
  apply pantsPlanarFundamentalGroupEquiv.injective
  rw [pantsPlanarFundamentalGroupEquiv_annularInclusionGenerator]
  exact pantsAnnularInclusionFreeBasis.repr_apply_coe i

/-- The entire fundamental group of each actual annular patch has this positive
winding-one class as a generator, with its actual radial retraction retained. -/
theorem pantsAnnularPatchPositiveClass_zpowers (i : Fin 2) :
    Subgroup.zpowers (pantsAnnularPatchPositiveClass i) = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro a
  refine ⟨(pantsAnnularPatchWindingEquiv i a).toAdd, ?_⟩
  apply (pantsAnnularPatchWindingEquiv i).injective
  rw [map_zpow, show pantsAnnularPatchWindingEquiv i (pantsAnnularPatchPositiveClass i) =
    Multiplicative.ofAdd (1 : ℤ) from (pantsAnnularPatchWindingEquiv i).apply_symm_apply _]
  simp only [← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]

/-- The image of the actual patch fundamental group is exactly the cyclic
subgroup generated by its true winding-one inclusion class. This does not yet
identify that cyclic group with a supplied geometric cuff stabilizer. -/
theorem pantsAnnularPatch_inclusion_range (i : Fin 2) :
    (FundamentalGroup.map (ContinuousMap.subtypeVal (pantsAnnularPatch i))
      (pantsAnnularPatchBasepoint i)).range = Subgroup.zpowers (pantsAnnularInclusionGenerator i) := by
  apply le_antisymm
  · rintro g ⟨a, rfl⟩
    have ha : a ∈ Subgroup.zpowers (pantsAnnularPatchPositiveClass i) := by
      rw [pantsAnnularPatchPositiveClass_zpowers]
      exact Subgroup.mem_top a
    obtain ⟨n, hn⟩ := ha
    refine ⟨n, ?_⟩
    rw [← hn, map_zpow]
    rfl
  · rintro g ⟨n, rfl⟩
    refine ⟨pantsAnnularPatchPositiveClass i ^ n, ?_⟩
    rw [map_zpow]
    rfl

end LowDimensionalTopology.Geometry.Surfaces
