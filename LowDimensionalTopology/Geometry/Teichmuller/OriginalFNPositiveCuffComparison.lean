/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicCurveSides
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCopyCollarGeometry
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffAlignedComparisonLift
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.PositiveAxisSideOrientation

/-! Whole analytic pants comparisons with matching book-left copy labels
preserve the positive full global cuff direction. A real inward seam lift
and its actual image under the same comparison rule out axis reversal. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option maxHeartbeats 1600000 in
/-- In any two supplied positive full global cuff frames, a whole analytic
comparison preserving the kernel and labels has a genuine normalized
positive dilation lift. The two actual book-left labels agree; no phase,
free-class, side or axis-orientation certificate is supplied. -/
theorem OriginalFNRealization.exists_positive_normalized_cuff_comparison
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (j : Fin (3 * g - 3)) (c left : Fin 2)
    (hleftD : OriginalFNCopyLeftGerm D j left) (hleftE : OriginalFNCopyLeftGerm E j left)
    (F : (D.pants (inc.copy (j, c)).1).Extension ≃ₜ (E.pants (inc.copy (j, c)).1).Extension)
    (hF : RiemannAnalyticMap (D.pants (inc.copy (j, c)).1).riemannSurface.toRiemannAtlas
      (E.pants (inc.copy (j, c)).1).riemannSurface.toRiemannAtlas F)
    (hK : F '' (D.pants (inc.copy (j, c)).1).kernel = (E.pants (inc.copy (j, c)).1).kernel)
    (hlabel : ∀ i, F '' range ((D.pants (inc.copy (j, c)).1).cuff i).curve =
      range ((E.pants (inc.copy (j, c)).1).cuff i).curve)
    {Γ Δ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (hq : let := S.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Δ N.halfPlaneCover)
    (A Q A' Q' : Deck) (s s' : ℝ) (hs : 0 < s) (hs' : 0 < s')
    (hA : A ∈ Γ) (hA' : A' ∈ Δ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hcov' : LiZhongQC.Covers N.halfPlaneCover A' (E.cuff j).toLoop)
    (hQ : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (hQ' : realSLMobius (Q' * A' * Q'⁻¹) = realSLMobius (hLogDilationSL s')) :
    ∃ SD SE B : Deck, ∃ d : ℝ,
      (∀ u, (D.pants (inc.copy (j, c)).1).projection
        ((D.pants (inc.copy (j, c)).1).model.halfPlaneCover u) = M.halfPlaneCover (SD • u)) ∧
      (∀ u, (E.pants (inc.copy (j, c)).1).projection
        ((E.pants (inc.copy (j, c)).1).model.halfPlaneCover u) = N.halfPlaneCover (SE • u)) ∧
      (range ((D.pants (inc.copy (j, c)).1).cuff (inc.copy (j, c)).2).curve =
        LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * SD) ''
          (HalfPlaneLine.vertical 0).carrier) ∧
      (∀ u, (E.pants (inc.copy (j, c)).1).model.halfPlaneCover (B • u) =
        F ((D.pants (inc.copy (j, c)).1).model.halfPlaneCover u)) ∧
      ∀ z : ℍ, ((((Q' * SE) * B * (Q * SD)⁻¹) • z : ℍ) : ℂ) = (Real.exp d : ℂ) * z := by
  let P := D.pants (inc.copy (j, c)).1
  let U := E.pants (inc.copy (j, c)).1
  let i := (inc.copy (j, c)).2
  obtain ⟨SD, hSD, _hprojectD, haxisD, _hUD, _hfrontD, _hcorrD⟩ :=
    OriginalFNIntrinsicPants.exists_ambient_collar_geometry_and_corrections P i
      (D.simple (inc.copy.symm ((inc.copy (j, c)).1, i)).1) hp A Q s hs hA
      (by simpa only [i, Prod.eta, Equiv.symm_apply_apply] using hcov) hQ
  obtain ⟨SE, hSE, _hprojectE, haxisE, _hUE, _hfrontE, _hcorrE⟩ :=
    OriginalFNIntrinsicPants.exists_ambient_collar_geometry_and_corrections U i
      (E.simple (inc.copy.symm ((inc.copy (j, c)).1, i)).1) hq A' Q' s' hs' hA'
      (by simpa only [i, Prod.eta, Equiv.symm_apply_apply] using hcov') hQ'
  obtain ⟨A₀, hA₀⟩ := P.model.exists_analyticHomeomorph_realSL U.model F hF
  obtain ⟨B, hB, haxis⟩ := exists_axis_aligned_realSL_of_cuff_comparison
    (P.cuff i) (U.cuff i) (U.simple i) F A₀ (Q * SD) (Q' * SE) hA₀ haxisD haxisE (hlabel i)
  let C : Deck := (Q' * SE) * B * (Q * SD)⁻¹
  obtain ⟨v, hvaxis, hvpoint⟩ := haxisD ▸ D.seam_start (j, c)
  let u : ℍ := (Q * SD)⁻¹ • v
  have hu : P.model.halfPlaneCover u = (D.seam (j, c)).curve 0 := hvpoint
  let f := P.model.halfPlaneCover_covering.liftPath (D.seam (j, c)).curve u hu.symm
  have hf (t : I) : P.model.halfPlaneCover (f t) = (D.seam (j, c)).curve t :=
    congrFun (P.model.halfPlaneCover_covering.liftPath_lifts (D.seam (j, c)).curve u hu.symm) t
  have hf0 : f 0 = u := P.model.halfPlaneCover_covering.liftPath_zero (D.seam (j, c)).curve u hu.symm
  let vD : C(I, ℍ) := ⟨fun t => (Q * SD) • f t, (continuous_const_smul _).comp f.continuous⟩
  let vE : C(I, ℍ) := ⟨fun t => (Q' * SE) • (B • f t),
    (continuous_const_smul _).comp ((continuous_const_smul _).comp f.continuous)⟩
  have hvD (t : I) : LiZhongQC.adjustProjection M.halfPlaneCover Q (vD t) =
      P.projection ((D.seam (j, c)).curve t) := by
    change M.halfPlaneCover (Q⁻¹ • ((Q * SD) • f t)) = _
    rw [mul_smul, inv_smul_smul, ← hSD, hf]
  have hvD0 : (vD 0).re = 0 := by
    change ((Q * SD) • f 0).re = 0
    rw [hf0, show (Q * SD) • u = v from smul_inv_smul _ _]
    exact hvaxis
  let pE : C(I, U.Extension) := (ContinuousMap.ofClass F).comp (D.seam (j, c)).curve
  have hpE0 : pE 0 ∈ range (U.cuff i).curve :=
    (hlabel i).le (mem_image_of_mem F (D.seam_start (j, c)))
  have hpEint (t : I) (ht : t ∈ Ioo (0 : I) 1) : pE t ∈ U.kernel :=
    hK.le (mem_image_of_mem F (D.seam_interior (j, c) t ht))
  have hvE (t : I) : LiZhongQC.adjustProjection N.halfPlaneCover Q' (vE t) = U.projection (pE t) := by
    change N.halfPlaneCover (Q'⁻¹ • ((Q' * SE) • (B • f t))) = _
    rw [mul_smul, inv_smul_smul, ← hSE, hB, hf]
    rfl
  have hvE0 : (vE 0).re = 0 := by
    have hh := haxis v hvaxis
    simpa only [vE, ContinuousMap.coe_mk, hf0, C, u, mul_smul] using hh
  let t : I := ⟨1 / 2, by norm_num⟩
  have ht : t ∈ Ioo (0 : I) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    constructor <;> norm_num
  have hsideD := D.intrinsic_curve_normalized_lift_side j left hleftD c
    (D.seam (j, c)).curve (D.seam_start (j, c)) (D.seam_interior (j, c))
    hp A Q s hs hA hcov hQ vD hvD hvD0 t ht
  have hsideE := E.intrinsic_curve_normalized_lift_side j left hleftE c pE hpE0 hpEint
    hq A' Q' s' hs' hA' hcov' hQ' vE hvE hvE0 t ht
  have hproduct : 0 < (vD t).re * (vE t).re := by
    by_cases hc : c = left
    · exact mul_pos_of_neg_of_neg (hsideD.2.mpr hc) (hsideE.2.mpr hc)
    · have hDpos : 0 < (vD t).re := lt_of_le_of_ne
        (le_of_not_gt (fun h => hc (hsideD.2.mp h))) hsideD.1.symm
      have hEpos : 0 < (vE t).re := lt_of_le_of_ne
        (le_of_not_gt (fun h => hc (hsideE.2.mp h))) hsideE.1.symm
      exact mul_pos hDpos hEpos
  have hCv : C • vD t = vE t := by
    change ((Q' * SE) * B * (Q * SD)⁻¹) • ((Q * SD) • f t) = (Q' * SE) • (B • f t)
    rw [mul_smul, inv_smul_smul, mul_smul]
  obtain ⟨d, hform, _hclock⟩ := positive_realSL_vertical_axis_translation_of_sign_product
    C haxis (vD t) (by rw [hCv]; exact hproduct)
  exact ⟨SD, SE, B, d, hSD, hSE, haxisD, hB, hform⟩

end LowDimensionalTopology.Geometry.Teichmuller
