/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAdjacentCopyCensus
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCoherentWordGeometry

/-! The literal original joining deck matrix identifies its whole chosen
pants chamber with the prescribed intrinsic cuff occurrence. Hence all
actual adjacent pants lifts use the same original joins and one common
source deck translate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius DiscreteGroups LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
local instance : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- The original actual deck matrix has its genuine SL action in the
same whole-disc coordinate; no change of cover or chosen seed is made. -/
theorem original_disc_deck_matrix_smul_coordinate
    (K : Deck) (hK : discCayleyMobius K ∈ M.group) (u : ℍ) :
    (⟨discCayleyMobius K, hK⟩ : M.group) • originalSLDiscCoordinate u =
      originalSLDiscCoordinate (K • u) := by
  apply Subtype.ext
  exact (originalSLDiscHomeomorph_coe K (originalSLDiscCoordinate u)).symm.trans
    (congrArg Subtype.val (originalSLDiscHomeomorph_coordinate K u))

set_option maxHeartbeats 1000000 in
/-- The SAME supplied joining word moves the original chosen lift of
this indexed pants onto this literal cuff occurrence, at every point of
the common global axis. The original native seed and self-gluing label are
retained, and either original peripheral orientation is allowed. -/
theorem OriginalFNCoherentCopyWordData.joined_pantsLift_eq_copyChamber
    {D : OriginalFNRealization M inc} {j : Fin (3 * g - 3)} {c : Fin 2}
    {perm : Equiv.Perm (Fin 3)} {B : Fin 2 → Deck} {A K : Deck} {reverse : Bool}
    (data : OriginalFNCoherentCopyWordData D j c perm B A K reverse)
    (hperm : perm 0 = (inc.copy (j, c)).2)
    (hK : ∀ u, M.halfPlaneCover (K • u) = M.halfPlaneCover u)
    (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (u : ℍ) (hu : u ∈ (hHyperbolicAxis A hA htA).carrier)
    (x : range (D.cuff j).curve) (hx : M.halfPlaneCover u = x.val) :
    (fun z : extendedUnitDisc =>
      (⟨discCayleyMobius K, M.cayley_conjugate_mem_group_of_deck K hK⟩ : M.group) • z) ''
        D.discPantsLift (inc.copy (j, c)).1 =
      (D.copyChamber j x (originalSLDiscCoordinate u) hx c).val := by
  let P := D.pants (inc.copy (j, c)).1
  let H := B 0
  have htH : 4 < (Matrix.trace H.val) ^ 2 := data.trace_sq 0
  have hH : realSLMobius H ≠ 1 := original_peripheral_period_nontrivial H htH
  have hrel : realSLMobius (K * H * K⁻¹) = realSLMobius A ∨
      realSLMobius (K * H * K⁻¹) = realSLMobius A⁻¹ := by
    cases hr : reverse
    · exact Or.inl (by simpa only [hr, Bool.false_eq_true, ite_false] using data.main_relation)
    · exact Or.inr (by simpa only [hr, ite_true] using data.main_relation)
  have haxis := actual_axis_image_of_projective_conjugacy H A K hH hA htH htA hrel
  have hpre : K⁻¹ • u ∈ (hHyperbolicAxis H hH htH).carrier := by
    obtain ⟨v, hv, hvu⟩ := haxis.symm.le hu
    rwa [← hvu, inv_smul_smul]
  obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
  have hHΓ : H ∈ Γ := (hΓ H).mpr (data.deck 0)
  have htrace : range (data.curves 0).curve =
      P.model.halfPlaneCover '' (hHyperbolicAxis H hH htH).carrier :=
    (data.curves 0).trace_eq_axis_image_of_covers hp H hHΓ hH htH (data.covers 0)
  have hmem : P.model.halfPlaneCover (K⁻¹ • u) ∈ range (P.cuff (inc.copy (j, c)).2).curve := by
    rw [← hperm, ← data.curve_trace 0, htrace]
    exact ⟨K⁻¹ • u, hpre, rfl⟩
  have hproj : P.projection (P.model.halfPlaneCover (K⁻¹ • u)) = x.val := by
    rw [data.projection_square_of_join_deck hK, smul_inv_smul, hx]
  have heq : P.model.halfPlaneCover (K⁻¹ • u) = (D.copyPointOver j x c).2.val.val :=
    P.projection_injOn_cuff (inc.copy (j, c)).2 hmem (D.copyPointOver_mem_cuff j x c)
      (hproj.trans (D.copyPointOver j x c).2.property.symm)
  let k : M.group := ⟨discCayleyMobius K, M.cayley_conjugate_mem_group_of_deck K hK⟩
  have hinv : k⁻¹ • originalSLDiscCoordinate u = originalSLDiscCoordinate (K⁻¹ • u) := by
    apply (MulAction.injective k)
    change k • (k⁻¹ • originalSLDiscCoordinate u) = k • originalSLDiscCoordinate (K⁻¹ • u)
    rw [smul_inv_smul]
    have hkact := original_disc_deck_matrix_smul_coordinate (M := M) K
      (show discCayleyMobius K ∈ M.group from M.cayley_conjugate_mem_group_of_deck K hK) (K⁻¹ • u)
    change k • originalSLDiscCoordinate (K⁻¹ • u) = originalSLDiscCoordinate (K • (K⁻¹ • u)) at hkact
    exact (hkact.trans (congrArg originalSLDiscCoordinate (smul_inv_smul K u))).symm
  apply D.intrinsicFiber_chamber_unique j x (originalSLDiscCoordinate u) (D.copyPointOver j x c)
  · refine ⟨k, ?_, rfl⟩
    rw [hinv]
    change (pantsNielsenExtensionModel M (D.component (inc.copy (j, c)).1).val P.seed).halfPlaneCover
      (K⁻¹ • u) = _
    rw [← data.model_eq]
    exact heq
  · exact D.copyChamber_rel j x (originalSLDiscCoordinate u) hx c


/-- Every distinct pair of actual closed chambers that meet is a common
whole-group translate of the two pants joined by the SAME original cuff
words. The original pants seeds, joins and two occurrence labels remain. -/
theorem OriginalFNRealization.intersecting_disc_chambers_are_joined_pants
    (D : OriginalFNRealization M inc)
    (perm : Fin (3 * g - 3) → Fin 2 → Equiv.Perm (Fin 3))
    (B : Fin (3 * g - 3) → Fin 2 → Fin 2 → Deck)
    (A : Fin (3 * g - 3) → Deck) (K : Fin (3 * g - 3) → Fin 2 → Deck)
    (reverse : Fin (3 * g - 3) → Fin 2 → Bool)
    (data : ∀ j c, OriginalFNCoherentCopyWordData D j c (perm j c) (B j c) (A j) (K j c) (reverse j c))
    (hperm : ∀ j c, perm j c 0 = (inc.copy (j, c)).2)
    (hK : ∀ j c u, M.halfPlaneCover (K j c • u) = M.halfPlaneCover u)
    (hAdeck : ∀ j u, M.halfPlaneCover (A j • u) = M.halfPlaneCover u)
    (hA : ∀ j, realSLMobius (A j) ≠ 1)
    (htA : ∀ j, 4 < (Matrix.trace (A j).val) ^ 2)
    (hcov : ∀ j, Covers M.halfPlaneCover (A j) (D.cuff j).toLoop)
    (U V : D.DiscCutChamber) (hne : U ≠ V)
    (hmeet : (closure U.val ∩ closure V.val).Nonempty) :
    ∃ (j : Fin (3 * g - 3)) (γ : M.group) (c d : Fin 2), c ≠ d ∧
      U.val = (fun z : extendedUnitDisc =>
        (γ * ⟨discCayleyMobius (K j c), M.cayley_conjugate_mem_group_of_deck (K j c) (hK j c)⟩) • z) ''
          D.discPantsLift (inc.copy (j, c)).1 ∧
      V.val = (fun z : extendedUnitDisc =>
        (γ * ⟨discCayleyMobius (K j d), M.cayley_conjugate_mem_group_of_deck (K j d) (hK j d)⟩) • z) ''
          D.discPantsLift (inc.copy (j, d)).1 := by
  classical
  have hpoint (j : Fin (3 * g - 3)) : ∃ u, u ∈ (hHyperbolicAxis (A j) (hA j) (htA j)).carrier := by
    obtain ⟨u, _v, hu, _hv, _hne⟩ := (hHyperbolicAxis (A j) (hA j) (htA j)).exists_two_points
    exact ⟨u, hu⟩
  choose u hu using hpoint
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hmem (j : Fin (3 * g - 3)) : M.halfPlaneCover (u j) ∈ range (D.cuff j).curve := by
    rw [(D.cuff j).trace_eq_axis_image_of_covers hp (A j)
      ((hΓ (A j)).mpr (hAdeck j)) (hA j) (htA j) (hcov j)]
    exact ⟨u j, hu j, rfl⟩
  let x : ∀ j, range (D.cuff j).curve := fun j => ⟨M.halfPlaneCover (u j), hmem j⟩
  obtain ⟨j, γ, c, d, hcd, hU, hV⟩ := D.intersecting_disc_chambers_common_translate
    x (fun j => originalSLDiscCoordinate (u j)) (fun _ => rfl) U V hne hmeet
  refine ⟨j, γ, c, d, hcd, ?_, ?_⟩
  · rw [hU, ← (data j c).joined_pantsLift_eq_copyChamber (hperm j c) (hK j c)
      (hA j) (htA j) (u j) (hu j) (x j) rfl, image_image]
    congr 1
  · rw [hV, ← (data j d).joined_pantsLift_eq_copyChamber (hperm j d) (hK j d)
      (hA j) (htA j) (u j) (hu j) (x j) rfl, image_image]
    congr 1

end LowDimensionalTopology.Geometry.Teichmuller
