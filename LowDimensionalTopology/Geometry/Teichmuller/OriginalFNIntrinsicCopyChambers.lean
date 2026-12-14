/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicCopyPoints
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCutFiber
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension

/-! Actual original intrinsic-copy points determine the entire adjacent
chambers in the unchanged universal cover. The reference realization is
arbitrary, and its given component enumeration and chosen stabilizers are
retained. In particular, distinct copies in a self-gluing remain distinct.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius DiscreteGroups DiscreteGroups.Action

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}

local instance intrinsicCopyDiscAction : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance intrinsicCopyDiscContinuous : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- A true deck transformation identifies the specified intrinsic point
with the prescribed ambient lift and moves its whole chosen chamber. -/
def originalFNIntrinsicFiberChamberRel (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) (x : range (D.cuff j).curve) (u : extendedUnitDisc)
    (y : originalFNCuffIntrinsicFiber D j x) (C : Set extendedUnitDisc) : Prop :=
  ∃ k : M.group,
    (pantsNielsenExtensionModel M (D.component y.1).val (D.pants y.1).seed).discCover (k⁻¹ • u) =
      y.2.val.val ∧
    (fun v : extendedUnitDisc => k • v) ''
      connectedComponentIn (M.discCover ⁻¹' (D.component y.1).val) (D.pants y.1).seed.val = C

set_option maxHeartbeats 800000 in
/-- Every actual intrinsic frontier fibre point has an actual adjacent
whole universal-cover chamber, with the genuine deck relation retained. -/
theorem OriginalFNRealization.intrinsicFiber_exists_chamber
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (u : extendedUnitDisc) (hu : M.discCover u = x.val)
    (y : originalFNCuffIntrinsicFiber D j x) :
    ∃ C ∈ cutAdjacentComponents
      (M.discCover ⁻¹' ⋃₀ range (fun k => range (D.cuff k).curve)) u,
      originalFNIntrinsicFiberChamberRel D j x u y C := by
  let L := range (fun k => range (D.cuff k).curve)
  let P := (D.component y.1).val
  let s := (D.pants y.1).seed
  let N := pantsNielsenExtensionModel M P s
  let C := connectedComponentIn (M.discCover ⁻¹' P) s.val
  obtain ⟨v, hv⟩ := N.discCover_surjective y.2.val.val
  have hvcl : v ∈ closure C := by
    rw [← pantsNielsenExtensionModel_preimage_closure_kernel M P s]
    change N.discCover v ∈ closure (D.pants y.1).kernel
    rw [hv]
    exact frontier_subset_closure y.2.val.property
  have hproj (z : extendedUnitDisc) : (D.pants y.1).projection (N.discCover z) = M.discCover z := by
    rw [(D.pants y.1).projection_eq_canonical]
    exact pantsNielsenExtensionProjection_discCover M P s z
  have hvu : M.discCover v = M.discCover u :=
    (hproj v).symm.trans ((congrArg (D.pants y.1).projection hv).trans
      (y.2.property.trans hu.symm))
  obtain ⟨k, hkv⟩ := (M.discCover_eq_iff_exists_smul v u).mp hvu
  let e : extendedUnitDisc ≃ₜ extendedUnitDisc := Homeomorph.smul k
  have hsK : s.val ∈ (M.discCover ⁻¹' ⋃₀ L)ᶜ := by
    obtain ⟨z, _hz, hPz⟩ := (D.component y.1).property
    exact connectedComponentIn_subset (⋃₀ L)ᶜ z (hPz.symm.le s.property)
  have hfull : C = connectedComponentIn (M.discCover ⁻¹' ⋃₀ L)ᶜ s.val :=
    M.geodesicComplement_chosenLift_eq_full_component L P (D.component y.1).property s
  have heK : e '' (M.discCover ⁻¹' ⋃₀ L)ᶜ = (M.discCover ⁻¹' ⋃₀ L)ᶜ :=
    M.discCut_image_compl L k
  have heC : e '' C = connectedComponentIn (M.discCover ⁻¹' ⋃₀ L)ᶜ (k • s.val) := by
    rw [hfull, e.image_connectedComponentIn hsK, heK]
    rfl
  have hucl : u ∈ closure (e '' C) := by
    rw [← e.image_closure]
    exact ⟨v, hvcl, hkv⟩
  refine ⟨e '' C, ⟨k • s.val, ?_, heC.symm, hucl⟩, k, ?_, rfl⟩
  · have hmem := mem_image_of_mem e hsK
    rwa [heK] at hmem
  · have hku : k⁻¹ • u = v := by rw [← hkv, inv_smul_smul]
    change N.discCover (k⁻¹ • u) = _
    rwa [hku]

set_option maxHeartbeats 800000 in
/-- The same entire actual chamber cannot represent two different
intrinsic fibre points, even when the two points are in one component. -/
theorem OriginalFNRealization.intrinsicFiber_point_unique
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (u : extendedUnitDisc)
    (y z : originalFNCuffIntrinsicFiber D j x) (C : Set extendedUnitDisc)
    (hy : originalFNIntrinsicFiberChamberRel D j x u y C)
    (hz : originalFNIntrinsicFiberChamberRel D j x u z C) : y = z := by
  rcases y with ⟨a, y⟩
  rcases z with ⟨b, z⟩
  obtain ⟨k, hk, hkC⟩ := hy
  obtain ⟨l, hl, hlC⟩ := hz
  let L := range (fun i => range (D.cuff i).curve)
  have hgeo : ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = T := by
    intro T hT
    obtain ⟨q, _hsimple, htrace⟩ := D.decomposing.1.1 T hT
    exact ⟨q, htrace⟩
  have himage (a : Fin (2 * g - 2)) (k : M.group) :
      M.discCover '' ((fun v : extendedUnitDisc => k • v) ''
        connectedComponentIn (M.discCover ⁻¹' (D.component a).val) (D.pants a).seed.val) =
        (D.component a).val := by
    have hconn := (M.geodesicComplement_open_pathConnected L (finite_range _) hgeo
      (D.component a).val (D.component a).property).2
    have hi := discCover_component_image M (D.component a).val hconn (D.pants a).seed
    rw [image_image]
    convert hi using 1
    congr 1
    funext v
    exact M.discCover_smul k v
  have hcomp : D.component a = D.component b := by
    apply Subtype.ext
    exact (himage a k).symm.trans
      ((congrArg (Set.image M.discCover) (hkC.trans hlC.symm)).trans (himage b l))
  have hba : b = a := (D.component.injective hcomp).symm
  cases hba
  have hpoints := M.cutKernel_eq_of_chamber_images (D.component a).val (D.pants a).seed
    u k l (hkC.trans hlC.symm)
  have hyz : y = z := Subtype.ext (Subtype.ext (hk.symm.trans (hpoints.trans hl)))
  cases hyz
  rfl

/-- The actual chamber associated to each literal prescribed copy, at
the specified original universal-cover lift. -/
def OriginalFNRealization.copyChamber
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (u : extendedUnitDisc) (hu : M.discCover u = x.val)
    (c : Fin 2) :
    {C : Set extendedUnitDisc // C ∈ cutAdjacentComponents
      (M.discCover ⁻¹' ⋃₀ range (fun k => range (D.cuff k).curve)) u} :=
  ⟨(D.intrinsicFiber_exists_chamber j x u hu (D.copyPointOver j x c)).choose,
    (D.intrinsicFiber_exists_chamber j x u hu (D.copyPointOver j x c)).choose_spec.1⟩

theorem OriginalFNRealization.copyChamber_rel
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (u : extendedUnitDisc) (hu : M.discCover u = x.val)
    (c : Fin 2) : originalFNIntrinsicFiberChamberRel D j x u (D.copyPointOver j x c)
      (D.copyChamber j x u hu c).val :=
  (D.intrinsicFiber_exists_chamber j x u hu (D.copyPointOver j x c)).choose_spec.2

theorem OriginalFNRealization.copyChamber_injective
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (u : extendedUnitDisc) (hu : M.discCover u = x.val) :
    Function.Injective (D.copyChamber j x u hu) := by
  intro c d h
  apply D.copyPointOver_injective j x
  apply D.intrinsicFiber_point_unique j x u _ _ (D.copyChamber j x u hu c).val
    (D.copyChamber_rel j x u hu c)
  exact (congrArg Subtype.val h).symm ▸ D.copyChamber_rel j x u hu d

/-- The two prescribed copies in any given original realization are
equivalent to ALL actual adjacent universal-cover chambers at the chosen
lift of the global cuff point. The genuine chamber relation is retained
by `copyChamber_rel`; self-glued sides are not identified. -/
def OriginalFNRealization.copyChamberEquiv
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (u : extendedUnitDisc) (hu : M.discCover u = x.val) :
    Fin 2 ≃ {C : Set extendedUnitDisc // C ∈ cutAdjacentComponents
      (M.discCover ⁻¹' ⋃₀ range (fun k => range (D.cuff k).curve)) u} := by
  let L := range (fun k => range (D.cuff k).curve)
  have huL : M.discCover u ∈ ⋃₀ L := by
    rw [hu]
    exact ⟨range (D.cuff j).curve, mem_range_self j, x.property⟩
  have hcard : Nat.card {C : Set extendedUnitDisc //
      C ∈ cutAdjacentComponents (M.discCover ⁻¹' ⋃₀ L) u} = 2 :=
    M.geodesicCut_disc_adjacent_components_ncard L (finite_range _)
      D.decomposing.1.2 D.decomposing.1.1 u huL
  letI : Finite {C : Set extendedUnitDisc //
      C ∈ cutAdjacentComponents (M.discCover ⁻¹' ⋃₀ L) u} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  apply Equiv.ofBijective (D.copyChamber j x u hu)
  apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨D.copyChamber_injective j x u hu, (Nat.card_fin 2).trans hcard.symm⟩

end LowDimensionalTopology.Geometry.Teichmuller
