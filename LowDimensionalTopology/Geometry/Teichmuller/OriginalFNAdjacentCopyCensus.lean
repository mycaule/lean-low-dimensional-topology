/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGlobalChamberConjugacy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCopyCurveChamber

/-! Every pair of distinct actual closed chambers meeting in the disc is
one common deck translate of the two literal occurrences of one original
cuff. The reference lifts are arbitrary, and self-glued copies stay distinct. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius DiscreteGroups
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
local instance : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance : LocallyPathConnectedSpace extendedUnitDisc :=
  discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
local instance : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- The unchanged full original cut is closed in the actual whole disc. -/
theorem OriginalFNRealization.discCut_isClosed (D : OriginalFNRealization M inc) :
    IsClosed (M.discCover ⁻¹' ⋃₀ range (fun j => range (D.cuff j).curve)) := by
  let := R.t2Space
  exact (((finite_range _).isCompact_sUnion (fun _ h => by
    obtain ⟨j, rfl⟩ := h
    exact (D.cuff j).isCompact_trace)).isClosed).preimage M.discCover_covering.continuous

/-- Every actual full complementary disc chamber is open. -/
theorem OriginalFNRealization.discCutChamber_isOpen
    (D : OriginalFNRealization M inc) (U : D.DiscCutChamber) : IsOpen U.val := by
  obtain ⟨v, _hv, hvU⟩ := U.property
  rw [← hvU]
  exact D.discCut_isClosed.isOpen_compl.connectedComponentIn

/-- A meeting of distinct actual closed chambers lies on the unchanged
original cut; it cannot lie inside either complementary chamber. -/
theorem OriginalFNRealization.discCutChamber_intersection_mem_cut
    (D : OriginalFNRealization M inc) (U V : D.DiscCutChamber) (hne : U ≠ V)
    (u : extendedUnitDisc) (huU : u ∈ closure U.val) (huV : u ∈ closure V.val) :
    u ∈ M.discCover ⁻¹' ⋃₀ range (fun j => range (D.cuff j).curve) := by
  by_contra hu
  let K := M.discCover ⁻¹' ⋃₀ range (fun j => range (D.cuff j).curve)
  let W := connectedComponentIn Kᶜ u
  have hW : IsOpen W := D.discCut_isClosed.isOpen_compl.connectedComponentIn
  have huW : u ∈ W := mem_connectedComponentIn hu
  obtain ⟨v, hvW, hvU⟩ := mem_closure_iff.mp huU W hW huW
  obtain ⟨w, hwW, hwV⟩ := mem_closure_iff.mp huV W hW huW
  obtain ⟨a, _ha, haU⟩ := U.property
  obtain ⟨b, _hb, hbV⟩ := V.property
  have hUW : U.val = W := haU.symm.trans
    ((connectedComponentIn_eq (haU.symm ▸ hvU)).trans (connectedComponentIn_eq hvW).symm)
  have hVW : V.val = W := hbV.symm.trans
    ((connectedComponentIn_eq (hbV.symm ▸ hwV)).trans (connectedComponentIn_eq hwW).symm)
  exact hne (Subtype.ext (hUW.trans hVW.symm))

/-- The same actual source deck transformation moves a literal occurrence
onto that same occurrence over the translated lift, including self-gluing. -/
theorem OriginalFNRealization.copyChamber_smul
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (u : extendedUnitDisc) (hu : M.discCover u = x.val)
    (c : Fin 2) (γ : M.group) :
    (fun v : extendedUnitDisc => γ • v) '' (D.copyChamber j x u hu c).val =
      (D.copyChamber j x (γ • u) ((M.discCover_smul γ u).trans hu) c).val := by
  obtain ⟨k, hk, hkC⟩ := D.copyChamber_rel j x u hu c
  apply D.intrinsicFiber_chamber_unique j x (γ • u) (D.copyPointOver j x c)
  · refine ⟨γ * k, ?_, ?_⟩
    · simpa only [mul_inv_rev, mul_smul, inv_smul_smul] using hk
    · rw [← hkC, image_image]
      congr 1
  · exact D.copyChamber_rel j x (γ • u) ((M.discCover_smul γ u).trans hu) c

/-- Along the same whole original cuff, both prescribed occurrences are
transported by ONE actual source deck transformation. No independent deck
choices for the two sides are made. -/
theorem OriginalFNRealization.copyChambers_common_translate
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x₀ x : range (D.cuff j).curve) (u₀ u : extendedUnitDisc)
    (hu₀ : M.discCover u₀ = x₀.val) (hu : M.discCover u = x.val) :
    ∃ γ : M.group, ∀ c : Fin 2,
      (fun v : extendedUnitDisc => γ • v) '' (D.copyChamber j x₀ u₀ hu₀ c).val =
        (D.copyChamber j x u hu c).val := by
  let hp := (isPathConnected_range (D.cuff j).continuous).joinedIn
    x₀.val x₀.property x.val x.property
  let p := hp.somePath
  let v := M.discCover_covering.liftPath p.toContinuousMap u₀ (p.source.trans hu₀.symm)
  have hv (t : I) : M.discCover (v t) = p t :=
    congrFun (M.discCover_covering.liftPath_lifts p.toContinuousMap u₀
      (p.source.trans hu₀.symm)) t
  have hv0 : v 0 = u₀ := M.discCover_covering.liftPath_zero p.toContinuousMap u₀
    (p.source.trans hu₀.symm)
  have hv1 : M.discCover (v 1) = x.val := (hv 1).trans p.target
  let q : Path u₀ (v 1) := ⟨v, hv0, rfl⟩
  obtain ⟨γ, hγ⟩ := (M.discCover_eq_iff_exists_smul (v 1) u).mp (hv1.trans hu.symm)
  refine ⟨γ, fun c => ?_⟩
  have hcont : (D.copyChamber j x₀ u₀ hu₀ c).val =
      (D.copyChamber j x (v 1) hv1 c).val :=
    D.copyChamber_eq_along_cuff_lift j c x₀ x u₀ (v 1) hu₀ hv1 q
      (fun t => (hv t).symm ▸ hp.somePath_mem t)
  rw [hcont, D.copyChamber_smul]
  exact D.copyChamber_congr_lift j x (γ • v 1) u
    ((M.discCover_smul γ (v 1)).trans hv1) hu c hγ

/-- Distinct actual chambers with meeting closures are the two separate
literal occurrences of one original cuff at that very meeting point. -/
theorem OriginalFNRealization.intersecting_disc_chambers_are_cuff_copies
    (D : OriginalFNRealization M inc) (U V : D.DiscCutChamber) (hne : U ≠ V)
    (u : extendedUnitDisc) (huU : u ∈ closure U.val) (huV : u ∈ closure V.val) :
    ∃ (j : Fin (3 * g - 3)) (x : range (D.cuff j).curve)
      (hu : M.discCover u = x.val) (c d : Fin 2),
      c ≠ d ∧ U.val = (D.copyChamber j x u hu c).val ∧
        V.val = (D.copyChamber j x u hu d).val := by
  have hcut := D.discCutChamber_intersection_mem_cut U V hne u huU huV
  obtain ⟨T, ⟨j, rfl⟩, hj⟩ := hcut
  let x : range (D.cuff j).curve := ⟨M.discCover u, hj⟩
  have hU : U.val ∈ cutAdjacentComponents
      (M.discCover ⁻¹' ⋃₀ range (fun j => range (D.cuff j).curve)) u := by
    obtain ⟨v, hv, hvU⟩ := U.property
    exact ⟨v, hv, hvU, huU⟩
  have hV : V.val ∈ cutAdjacentComponents
      (M.discCover ⁻¹' ⋃₀ range (fun j => range (D.cuff j).curve)) u := by
    obtain ⟨v, hv, hvV⟩ := V.property
    exact ⟨v, hv, hvV, huV⟩
  let E := D.copyChamberEquiv j x u rfl
  let c := E.symm ⟨U.val, hU⟩
  let d := E.symm ⟨V.val, hV⟩
  have hc : (D.copyChamber j x u rfl c).val = U.val :=
    congrArg Subtype.val (E.apply_symm_apply ⟨U.val, hU⟩)
  have hd : (D.copyChamber j x u rfl d).val = V.val :=
    congrArg Subtype.val (E.apply_symm_apply ⟨V.val, hV⟩)
  refine ⟨j, x, rfl, c, d, ?_, hc.symm, hd.symm⟩
  intro hcd
  exact hne (Subtype.ext (hc.symm.trans (hcd ▸ hd)))

/-- Arbitrary distinct actual closed pants chambers meeting anywhere are
ONE common deck translate of the two literal occurrences over a supplied
reference lift of ONE original cuff. All copy labels remain explicit. -/
theorem OriginalFNRealization.intersecting_disc_chambers_common_translate
    (D : OriginalFNRealization M inc)
    (x₀ : ∀ j, range (D.cuff j).curve) (u₀ : Fin (3 * g - 3) → extendedUnitDisc)
    (hu₀ : ∀ j, M.discCover (u₀ j) = (x₀ j).val)
    (U V : D.DiscCutChamber) (hne : U ≠ V)
    (hmeet : (closure U.val ∩ closure V.val).Nonempty) :
    ∃ (j : Fin (3 * g - 3)) (γ : M.group) (c d : Fin 2), c ≠ d ∧
      U.val = (fun v : extendedUnitDisc => γ • v) ''
        (D.copyChamber j (x₀ j) (u₀ j) (hu₀ j) c).val ∧
      V.val = (fun v : extendedUnitDisc => γ • v) ''
        (D.copyChamber j (x₀ j) (u₀ j) (hu₀ j) d).val := by
  obtain ⟨u, huU, huV⟩ := hmeet
  obtain ⟨j, x, hu, c, d, hcd, hU, hV⟩ :=
    D.intersecting_disc_chambers_are_cuff_copies U V hne u huU huV
  obtain ⟨γ, hγ⟩ := D.copyChambers_common_translate j (x₀ j) x (u₀ j) u (hu₀ j) hu
  exact ⟨j, γ, c, d, hcd, hU.trans (hγ c).symm, hV.trans (hγ d).symm⟩

end LowDimensionalTopology.Geometry.Teichmuller
