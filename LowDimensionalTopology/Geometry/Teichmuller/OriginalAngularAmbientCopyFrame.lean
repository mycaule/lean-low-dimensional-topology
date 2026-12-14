/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPantsCuffClocks
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsProjectedCuffPeriods
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffLiftAxis
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimplePrimitiveGeodesic

/-! Align a given ambient full cuff period and frame with each unchanged
actual intrinsic copy. Simplicity identifies the complete lifted boundary
line; actual full primitivity gives only the two possible orientations.
The ambient period and normalization are never replaced. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- Projectively equal actual matrices cover precisely the same literal
full loop. The original path and its full endpoint relation are retained. -/
theorem covers_of_projectively_equal_period
    {Y : Type} [TopologicalSpace Y] {p : ℍ → Y} (B A : Deck)
    (he : realSLMobius B = realSLMobius A) (α : LiZhongQC.Loop Y)
    (hcov : LiZhongQC.Covers p A α) : LiZhongQC.Covers p B α := by
  have hact (u : ℍ) : B • u = A • u := by
    have h := congrArg (fun E : ℍ ≃ᵢ ℍ => E u) (hSLIsometry_eq_of_realSLMobius_eq B A he)
    exact h
  obtain ⟨γ, hγ, hpγ, hend⟩ := hcov
  exact ⟨γ, hγ, hpγ, hend.trans (hact (γ 0)).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every specified intrinsic copy has an actual covering square in the
GIVEN ambient positive frame. Its full intrinsic traversal is retained
explicitly in either orientation; no side or own-period input is supplied. -/
theorem OriginalFNIntrinsicPants.exists_ambient_normalized_copy_frame
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    (hq : Function.Injective ((global i).periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (global i).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    ∃ S B : Deck,
      (∀ u, D.projection (D.model.halfPlaneCover u) = M.halfPlaneCover (S • u)) ∧
      (∀ u, D.model.halfPlaneCover (B • u) = D.model.halfPlaneCover u) ∧
      (LiZhongQC.Covers D.model.halfPlaneCover B (D.cuff i).toLoop ∨
        LiZhongQC.Covers D.model.halfPlaneCover B ⟨(D.cuff i).toLoop.1, (D.cuff i).toLoop.2.symm⟩) ∧
      realSLMobius ((Q * S) * B * (Q * S)⁻¹) = realSLMobius (hLogDilationSL s) ∧
      (∀ z, D.projection (LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q z) := by
  let := R.toRiemannAtlas.toChartedSpace
  have hA := positive_normal_form_projectively_nontrivial A Q s hs hQA
  have htA := (global i).trace_sq_gt_four_of_actual_covers hp A hAΓ hA hcov
  have hdeckA := LiZhongQC.s30a_p_smul hp hAΓ
  obtain ⟨E, _hcanonical, hE⟩ := D.exists_canonical_projection_realSL
  obtain ⟨u, hu⟩ := D.model.halfPlaneCover_surjective ((D.cuff i).curve 0)
  have hglobal : M.halfPlaneCover (E • u) ∈ range (global i).curve := by
    rw [← hE, hu]
    exact D.projection_image_cuff i ▸ mem_image_of_mem D.projection (mem_range_self 0)
  have htraceA := (global i).trace_eq_axis_image_of_covers hp A hAΓ hA htA hcov
  obtain ⟨v, hv, hvproj⟩ := htraceA ▸ hglobal
  obtain ⟨T, hTΓ, hTu⟩ := (hp.2.2.2 (E • u) v).mp hvproj.symm
  let S := T * E
  have hS (w : ℍ) : D.projection (D.model.halfPlaneCover w) = M.halfPlaneCover (S • w) := by
    rw [hE]
    change M.halfPlaneCover (E • w) = M.halfPlaneCover ((T * E) • w)
    rw [mul_smul, LiZhongQC.s30a_p_smul hp hTΓ]
  have hSu : S • u = v := by simpa only [S, mul_smul] using hTu
  have hown : D.model.halfPlaneCover u ∈ range (D.cuff i).curve := hu ▸ mem_range_self 0
  obtain ⟨H, hH, htH, hdeckH, hcovH, huH, htraceH⟩ :=
    (D.cuff i).exists_actual_axis_through_lift u hown
  let K := S * H * S⁻¹
  have hK : realSLMobius K ≠ 1 := hSL_nontrivial_conjugation H S hH
  have htK : 4 < (Matrix.trace K.val) ^ 2 := by
    dsimp only [K]
    rwa [hSL_trace_conjugation]
  have hKaxis : (hHyperbolicAxis K hK htK).carrier =
      (S • · : ℍ → ℍ) '' (hHyperbolicAxis H hH htH).carrier := by
    rw [hHyperbolicAxis_conjugation H S hH htH, HalfPlaneLine.realGLMap_carrier]
    rfl
  have htraceK : M.halfPlaneCover '' (hHyperbolicAxis K hK htK).carrier = range (global i).curve := by
    rw [hKaxis, image_image]
    calc
      (fun w => M.halfPlaneCover (S • w)) '' (hHyperbolicAxis H hH htH).carrier =
          (D.projection ∘ D.model.halfPlaneCover) '' (hHyperbolicAxis H hH htH).carrier :=
        congrArg (fun f : ℍ → X => f '' (hHyperbolicAxis H hH htH).carrier) (funext fun w => (hS w).symm)
      _ = D.projection '' range (D.cuff i).curve := by rw [image_comp, ← htraceH]
      _ = range (global i).curve := D.projection_image_cuff i
  have hvK : v ∈ (hHyperbolicAxis K hK htK).carrier := by
    rw [hKaxis]
    exact ⟨u, huH, hSu⟩
  have haxes : hHyperbolicAxis K hK htK = hHyperbolicAxis A hA htA :=
    (global i).complete_lift_line_unique hq _ _ v hvK hv htraceK.le htraceA.symm.le
  have hsame : MobiusSameFixedPoints (realSLMobius K) (realSLMobius A) := by
    intro p
    change p ∈ Function.fixedPoints (realSLMobius K).val ↔ p ∈ Function.fixedPoints (realSLMobius A).val
    rw [← hHyperbolicAxis_idealEndpoints K hK htK, ← hHyperbolicAxis_idealEndpoints A hA htA, haxes]
  have hsameDisc : MobiusSameFixedPoints (discCayleyMobius K) (discCayleyMobius A) :=
    (mobiusSameFixedPoints_conjugation (realSLMobius K) (realSLMobius A) cayleyMobius).mpr hsame
  have hprimK := (D.projected_cuff_period_simple_primitive i S hS H hH htH hdeckH hcovH).2
  have hprimA := (global i).discPeriod_isPrimitive_of_covers M hq A hdeckA hA htA hcov
  have hhyperK : MobiusHyperbolic (discCayleyMobius K) :=
    (mobiusHyperbolic_isConj (isConj_iff.mpr ⟨cayleyMobius, rfl⟩)).mp
      ((realSLMobius_hyperbolic_iff K hK).mpr htK)
  have hdiscInv : discCayleyMobius A⁻¹ = (discCayleyMobius A)⁻¹ := by
    dsimp only [discCayleyMobius]
    rw [map_inv]
    group
  have hor : realSLMobius K = realSLMobius A ∨ realSLMobius K = realSLMobius A⁻¹ := by
    rcases hprimK.eq_or_inv_of_same_fixedPoints hprimA hhyperK hsameDisc with h | h
    · exact Or.inl ((discCayleyMobius_eq_iff K A).mp h)
    · exact Or.inr ((discCayleyMobius_eq_iff K A⁻¹).mp (h.trans hdiscInv.symm))
  let B := S⁻¹ * A * S
  have horB : realSLMobius B = realSLMobius H ∨ realSLMobius B = realSLMobius H⁻¹ := by
    rcases hor with h | h
    · left
      simp only [B, map_mul, map_inv]
      rw [← h]
      simp [K, map_mul, map_inv, mul_assoc]
    · right
      have heA : realSLMobius A = (realSLMobius K)⁻¹ := by rw [h, map_inv, inv_inv]
      simp only [B, map_mul, map_inv]
      rw [heA]
      simp [K, map_mul, map_inv, mul_assoc]
  have hact (B₀ : Deck) (he : realSLMobius B = realSLMobius B₀) (w : ℍ) : B • w = B₀ • w := by
    exact congrArg (fun F : ℍ ≃ᵢ ℍ => F w) (hSLIsometry_eq_of_realSLMobius_eq B B₀ he)
  have hdeckB (w : ℍ) : D.model.halfPlaneCover (B • w) = D.model.halfPlaneCover w := by
    rcases horB with h | h
    · rw [hact H h, hdeckH]
    · rw [hact H⁻¹ h, ← hdeckH (H⁻¹ • w), smul_inv_smul]
  have hcovB : LiZhongQC.Covers D.model.halfPlaneCover B (D.cuff i).toLoop ∨
      LiZhongQC.Covers D.model.halfPlaneCover B ⟨(D.cuff i).toLoop.1, (D.cuff i).toLoop.2.symm⟩ := by
    rcases horB with h | h
    · exact Or.inl (covers_of_projectively_equal_period B H h _ hcovH)
    · exact Or.inr (covers_of_projectively_equal_period B H⁻¹ h _ (covers_reverse hcovH))
  refine ⟨S, B, hS, hdeckB, hcovB, ?_, ?_⟩
  · have he : (Q * S) * B * (Q * S)⁻¹ = Q * A * Q⁻¹ := by dsimp only [B]; group
    rw [he]
    exact hQA
  · intro z
    change D.projection (D.model.halfPlaneCover ((Q * S)⁻¹ • z)) = M.halfPlaneCover (Q⁻¹ • z)
    rw [hS]
    congr 1
    simp only [mul_inv_rev, mul_smul, smul_inv_smul]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
