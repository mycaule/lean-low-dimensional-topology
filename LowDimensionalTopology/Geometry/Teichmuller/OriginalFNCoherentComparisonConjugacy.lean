/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedPeripheralComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCoherentWordGeometry
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAlignedCuffComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGivenLiftClockConjugacy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNJoinedPeripheralConjugacy

/-! Equal actual full cuff lengths produce a whole analytic comparison
whose one actual joined SL lift conjugates BOTH exact specified peripheral
words. Common book-left excludes the simultaneous inverse alternative;
the actual full BV period then fixes the main word without a power change. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option maxHeartbeats 2400000 in
/-- Actual fixed-word coherent data and equal global full lengths produce
a whole analytic pants comparison with simultaneous exact main and joined
neighbor conjugacy. No two-word conjugacy or direction certificate is an
input; all supplied matrices, joining words and original periods are retained. -/
theorem OriginalFNCoherentCopyWordData.exists_comparison_with_exact_joined_conjugacy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    {D : OriginalFNRealization M inc} {E : OriginalFNRealization N inc}
    {j : Fin (3 * g - 3)} {c : Fin 2} {perm : Equiv.Perm (Fin 3)}
    {B C : Fin 2 → Deck} {A A' K K' : Deck} {reverse : Bool}
    (dD : OriginalFNCoherentCopyWordData D j c perm B A K reverse)
    (dE : OriginalFNCoherentCopyWordData E j c perm C A' K' reverse)
    (hperm : perm 0 = (inc.copy (j, c)).2)
    (hlen : ∀ k, (D.cuff k).length = (E.cuff k).length)
    (left : Fin 2) (hleftD : OriginalFNCopyLeftGerm D j left) (hleftE : OriginalFNCopyLeftGerm E j left)
    (hdeckA : ∀ u, M.halfPlaneCover (A • u) = M.halfPlaneCover u)
    (hdeckA' : ∀ u, N.halfPlaneCover (A' • u) = N.halfPlaneCover u)
    (hdeckK : ∀ u, M.halfPlaneCover (K • u) = M.halfPlaneCover u)
    (hdeckK' : ∀ u, N.halfPlaneCover (K' • u) = N.halfPlaneCover u)
    (hA : realSLMobius A ≠ 1) (hA' : realSLMobius A' ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htA' : 4 < (Matrix.trace A'.val) ^ 2)
    (hcovA : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hcovA' : LiZhongQC.Covers N.halfPlaneCover A' (E.cuff j).toLoop) :
    ∃ (V : Deck) (F : (D.pants (inc.copy (j, c)).1).Extension ≃ₜ
        (E.pants (inc.copy (j, c)).1).Extension),
      RiemannAnalyticMap (D.pants (inc.copy (j, c)).1).riemannSurface.toRiemannAtlas
        (E.pants (inc.copy (j, c)).1).riemannSurface.toRiemannAtlas F ∧
      F '' (D.pants (inc.copy (j, c)).1).kernel = (E.pants (inc.copy (j, c)).1).kernel ∧
      F '' closure (D.pants (inc.copy (j, c)).1).kernel = closure (E.pants (inc.copy (j, c)).1).kernel ∧
      (∀ i, F '' range ((D.pants (inc.copy (j, c)).1).cuff i).curve =
        range ((E.pants (inc.copy (j, c)).1).cuff i).curve) ∧
      (∀ u, (E.pants (inc.copy (j, c)).1).model.halfPlaneCover (V • u) =
        F ((D.pants (inc.copy (j, c)).1).model.halfPlaneCover u)) ∧
      let W := K' * V * K⁻¹
      realSLMobius (W * A * W⁻¹) = realSLMobius A' ∧
        realSLMobius (W * (K * B 1 * K⁻¹) * W⁻¹) = realSLMobius (K' * C 1 * K'⁻¹) := by
  obtain ⟨V, F, hF, hKer, hcl, hlabels, hcover, hpair⟩ := dD.exists_comparison_of_global_lengths dE hlen
  let W := K' * V * K⁻¹
  have hsource : realSLMobius K * realSLMobius (B 0) * (realSLMobius K)⁻¹ =
      if reverse then (realSLMobius A)⁻¹ else realSLMobius A := by
    simpa only [map_mul, map_inv] using dD.main_relation
  have htarget : realSLMobius K' * realSLMobius (C 0) * (realSLMobius K')⁻¹ =
      if reverse then (realSLMobius A')⁻¹ else realSLMobius A' := by
    simpa only [map_mul, map_inv] using dE.main_relation
  have hpair' := hpair
  simp only [map_mul, map_inv] at hpair'
  have hjoined := joined_peripheral_pair_conjugacy_alternative
    (realSLMobius (B 0)) (realSLMobius (B 1)) (realSLMobius (C 0)) (realSLMobius (C 1))
    (realSLMobius A) (realSLMobius A') (realSLMobius K) (realSLMobius K') (realSLMobius V)
    reverse hsource htarget hpair'
  have hmainCases : realSLMobius (W * A * W⁻¹) = realSLMobius A' ∨
      realSLMobius (W * A * W⁻¹) = realSLMobius A'⁻¹ := by
    rcases hjoined with h | h
    · exact Or.inl (by simpa only [W, map_mul, map_inv] using h.1)
    · exact Or.inr (by simpa only [W, map_mul, map_inv] using h.1)
  obtain ⟨Q, s, hs, hQ⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  obtain ⟨Q', s', hs', hQ'⟩ := realSLMobius_hyperbolic_positive_log_normal_form A'
    ((realSLMobius_hyperbolic_iff A' hA').mpr htA')
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨Δ, hΔ, hp'⟩ := N.exists_halfPlaneCover_uniformization
  have hAmem : A ∈ Γ := (hΓ A).mpr hdeckA
  have hA'mem : A' ∈ Δ := (hΔ A').mpr hdeckA'
  have haxis := normalized_axis_of_projective_conjugacy_or_inverse
    A A' Q Q' W s s' hs hs' hA hA' htA htA' hQ hQ' hmainCases
  have he : (Q' * K') * V * (Q * K)⁻¹ = Q' * W * Q⁻¹ := by dsimp only [W]; group
  have haxis' : ∀ z : ℍ, z.re = 0 → ((((Q' * K') * V * (Q * K)⁻¹) • z : ℍ)).re = 0 := by
    intro z hz
    rw [he]
    exact haxis z hz
  obtain ⟨d, hscale⟩ := D.normalized_given_cuff_comparison_is_dilation E j c left hleftD hleftE
    F hKer hlabels hp hp' A Q A' Q' s s' hs hs' hAmem hA'mem hcovA hcovA' hQ hQ'
    K K' V (dD.projection_square_of_join_deck hdeckK) (dE.projection_square_of_join_deck hdeckK')
    (dD.cuff_trace_in_joined_positive_frame hperm Q s hs hA htA hQ) hcover haxis'
  have hscale' : ∀ z : ℍ, (((Q' * W * Q⁻¹) • z : ℍ) : ℂ) = (Real.exp d : ℂ) * z := by
    intro z
    rw [← he]
    exact hscale z
  have hmain := originalCuff_given_lift_conjugacy_of_normalized_scaling (D.cuff j) (E.cuff j)
    hp hp' A A' Q Q' W s s' d hs hs' hAmem hA'mem hcovA hcovA' hQ hQ' (hlen j) hscale'
  have hneighbor := joined_peripheral_neighbor_conjugacy_of_main
    (realSLMobius (B 0)) (realSLMobius (B 1)) (realSLMobius (C 0)) (realSLMobius (C 1))
    (realSLMobius A) (realSLMobius A') (realSLMobius K) (realSLMobius K') (realSLMobius V)
    reverse hsource htarget hpair' (realSL_hyperbolic_ne_inverse A' htA')
    (by simpa only [W, map_mul, map_inv] using hmain)
  refine ⟨V, F, hF, hKer, hcl, hlabels, hcover, hmain, ?_⟩
  simpa only [W, map_mul, map_inv] using hneighbor

end LowDimensionalTopology.Geometry.Teichmuller
