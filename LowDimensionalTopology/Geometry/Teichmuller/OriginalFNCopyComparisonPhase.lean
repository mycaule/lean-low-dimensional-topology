/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPositiveCuffComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNormalizedPhaseTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicCuffComparison

/-! The actual boundary map induced by a whole positive analytic pants
comparison preserves the given global cuff's complete ordered BV phase.
The positive direction follows from its actual inward kernel and book-left
copy, rather than an additional peripheral free-class certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option maxHeartbeats 1800000 in
/-- Every literal copy comparison preserves all ordered phases on the
actual global cuff. Whole comparison analyticity, kernel and label matching
and the two matching actual book-left predicates supply its direction. -/
theorem OriginalFNRealization.copyCuffTraceComparison_preserves_phase
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (j : Fin (3 * g - 3)) (c left : Fin 2)
    (hleftD : OriginalFNCopyLeftGerm D j left) (hleftE : OriginalFNCopyLeftGerm E j left)
    (a₀ a₁ : range (D.cuff j).curve) :
    originalCuffTwistPhase (E.cuff j) (E.simple j)
      (D.copyCuffTraceComparison E F hlabel (j, c) a₀)
      (D.copyCuffTraceComparison E F hlabel (j, c) a₁) =
      originalCuffTwistPhase (D.cuff j) (D.simple j) a₀ a₁ := by
  let a := (inc.copy (j, c)).1
  let i := (inc.copy (j, c)).2
  let P := D.pants a
  let U := E.pants a
  let T := D.copyCuffTraceComparison E F hlabel (j, c)
  obtain ⟨Γ, hp, A, Q, s, hs, hA, hcov, hQ, _v, _hv, _hv0⟩ := D.exists_normalized_seam_lift j c
  obtain ⟨Δ, hp', A', Q', s', hs', hA', hcov', hQ', _w, _hw, _hw0⟩ := E.exists_normalized_seam_lift j c
  obtain ⟨SD, SE, B, d, hSD, hSE, haxisD, hB, hform⟩ :=
    D.exists_positive_normalized_cuff_comparison E j c left hleftD hleftE
      (F a) (hF a) (hK a) (hlabel a) hp hp' A Q A' Q' s s' hs hs' hA hA' hcov hcov' hQ hQ'
  let C : Deck := (Q' * SE) * B * (Q * SD)⁻¹
  have hprojectD (z : ℍ) : P.projection
      (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * SD) z) =
      LiZhongQC.adjustProjection M.halfPlaneCover Q z := by
    rw [show LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * SD) z =
      P.model.halfPlaneCover ((Q * SD)⁻¹ • z) from rfl, hSD]
    change M.halfPlaneCover (SD • ((Q * SD)⁻¹ • z)) = M.halfPlaneCover (Q⁻¹ • z)
    congr 1
    simp only [mul_inv_rev, mul_smul, smul_inv_smul]
  have hprojectE (z : ℍ) : U.projection
      (LiZhongQC.adjustProjection U.model.halfPlaneCover (Q' * SE) z) =
      LiZhongQC.adjustProjection N.halfPlaneCover Q' z := by
    rw [show LiZhongQC.adjustProjection U.model.halfPlaneCover (Q' * SE) z =
      U.model.halfPlaneCover ((Q' * SE)⁻¹ • z) from rfl, hSE]
    change N.halfPlaneCover (SE • ((Q' * SE)⁻¹ • z)) = N.halfPlaneCover (Q'⁻¹ • z)
    congr 1
    simp only [mul_inv_rev, mul_smul, smul_inv_smul]
  have hcover (z : ℍ) :
      LiZhongQC.adjustProjection U.model.halfPlaneCover (Q' * SE) (C • z) =
      F a (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * SD) z) := by
    have he : (Q' * SE)⁻¹ * C = B * (Q * SD)⁻¹ := by dsimp only [C]; group
    change U.model.halfPlaneCover ((Q' * SE)⁻¹ • (C • z)) =
      F a (P.model.halfPlaneCover ((Q * SD)⁻¹ • z))
    rw [← mul_smul, he, mul_smul, hB]
  have hlift (b : range (D.cuff j).curve) : ∃ z : ℍ, z.re = 0 ∧
      LiZhongQC.adjustProjection M.halfPlaneCover Q z = b.val ∧
      LiZhongQC.adjustProjection N.halfPlaneCover Q' (C • z) = (T b).val := by
    let x : range (P.cuff i).curve :=
      ⟨(D.copyPointOver j b c).2.val.val, D.copyPointOver_mem_cuff j b c⟩
    obtain ⟨z, hz, hzx⟩ := haxisD.le x.property
    refine ⟨z, hz, ?_, ?_⟩
    · calc
        LiZhongQC.adjustProjection M.halfPlaneCover Q z =
            P.projection (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * SD) z) :=
          (hprojectD z).symm
        _ = P.projection x.val := congrArg P.projection hzx
        _ = b.val := (D.copyPointOver j b c).2.property
    · calc
        LiZhongQC.adjustProjection N.halfPlaneCover Q' (C • z) =
            U.projection (LiZhongQC.adjustProjection U.model.halfPlaneCover (Q' * SE) (C • z)) :=
          (hprojectE (C • z)).symm
        _ = U.projection (F a (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * SD) z)) :=
          congrArg U.projection (hcover z)
        _ = U.projection (F a x.val) := congrArg (fun y => U.projection (F a y)) hzx
        _ = (T b).val := (D.copyCuffTraceComparison_val E F hlabel (j, c) b).symm
  have hlen' := P.global_cuff_length_eq_of_analytic_comparison U
    (fun k => D.simple (inc.copy.symm (a, k)).1)
    (fun k => E.simple (inc.copy.symm (a, k)).1) (F a) (hF a) (hlabel a) i
  have hlen : (D.cuff j).length = (E.cuff j).length := by
    simpa only [a, i, Prod.eta, Equiv.symm_apply_apply] using hlen'.symm
  obtain ⟨z₀, hz₀, hza₀, hzb₀⟩ := hlift a₀
  obtain ⟨z₁, hz₁, hza₁, hzb₁⟩ := hlift a₁
  exact (originalCuff_phases_eq_of_normalized_dilation (D.cuff j) (E.cuff j)
    (D.simple j) (E.simple j) hp hp' A Q A' Q' s s' hs hs' hA hA' hcov hcov' hQ hQ'
    hlen C d hform a₀ a₁ (T a₀) (T a₁) z₀ z₁ hz₀ hz₁ hza₀ hza₁ hzb₀ hzb₁).symm

end LowDimensionalTopology.Geometry.Teichmuller
