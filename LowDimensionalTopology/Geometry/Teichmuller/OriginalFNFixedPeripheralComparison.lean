/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedPeripheralData
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGivenPeripheralConjugacy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicLengthRigidity

/-! The actual fixed-word peripheral data supply a whole analytic pants
comparison retaining the same two specified generators simultaneously.
The only remaining alternative is simultaneous inversion of both words. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian DiscreteGroups
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option maxHeartbeats 1800000 in
/-- Equal global full lengths compare the actual coherent peripheral data
on one specified intrinsic copy. All original cuff labels, kernels, whole
covering square and the simultaneous two-word alternative are retained. -/
theorem OriginalFNCoherentCopyWordData.exists_comparison_of_global_lengths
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
    (hlen : ∀ k, (D.cuff k).length = (E.cuff k).length) :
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
      ((realSLMobius (V * B 0 * V⁻¹) = realSLMobius (C 0) ∧
          realSLMobius (V * B 1 * V⁻¹) = realSLMobius (C 1)) ∨
        (realSLMobius (V * (B 0)⁻¹ * V⁻¹) = realSLMobius (C 0) ∧
          realSLMobius (V * (B 1)⁻¹ * V⁻¹) = realSLMobius (C 1))) := by
  let P := D.pants (inc.copy (j, c)).1
  let U := E.pants (inc.copy (j, c)).1
  have hNEP : IsNonElementary P.model.group := by
    rw [dD.model_eq]
    exact pantsNielsenStabilizer_nonElementary M _ P.seed P.pants
  have hNEU : IsNonElementary U.model.group := by
    rw [dE.model_eq]
    exact pantsNielsenStabilizer_nonElementary N _ U.seed U.pants
  have hcoreP : P.kernel = P.model.discCover ''
      (Subtype.val ⁻¹' (originalHyperbolicDiscGroup P.model).asFuchsianDisc.nielsenRegion hNEP) := by
    have hh (T : HyperbolicSurfaceModel P.riemannSurface)
        (hT : T = pantsNielsenExtensionModel M _ P.seed) (hNT : IsNonElementary T.group) :
        P.kernel = T.discCover ''
          (Subtype.val ⁻¹' (originalHyperbolicDiscGroup T).asFuchsianDisc.nielsenRegion hNT) := by
      subst T
      exact pantsOriginalKernel_eq_projected_nielsenCore M _ P.seed P.pants
    exact hh P.model dD.model_eq hNEP
  have hcoreU : U.kernel = U.model.discCover ''
      (Subtype.val ⁻¹' (originalHyperbolicDiscGroup U.model).asFuchsianDisc.nielsenRegion hNEU) := by
    have hh (T : HyperbolicSurfaceModel U.riemannSurface)
        (hT : T = pantsNielsenExtensionModel N _ U.seed) (hNT : IsNonElementary T.group) :
        U.kernel = T.discCover ''
          (Subtype.val ⁻¹' (originalHyperbolicDiscGroup T).asFuchsianDisc.nielsenRegion hNT) := by
      subst T
      exact pantsOriginalKernel_eq_projected_nielsenCore N _ U.seed U.pants
    exact hh U.model dE.model_eq hNEU
  have hqinj : Function.Injective (fun i => range (dD.curves i).curve) := by
    intro i k h
    apply perm.injective
    apply P.distinct
    exact (dD.curve_trace i).symm.trans (h.trans (dD.curve_trace k))
  have hrinj : Function.Injective (fun i => range (dE.curves i).curve) := by
    intro i k h
    apply perm.injective
    apply U.distinct
    exact (dE.curve_trace i).symm.trans (h.trans (dE.curve_trace k))
  have hqcensus : range (fun i => range (dD.curves i).curve) =
      {T | ∃ x ∈ frontier P.kernel, connectedComponentIn (frontier P.kernel) x = T} := by
    calc
      range (fun i => range (dD.curves i).curve) = range (fun i => range (P.cuff (perm i)).curve) :=
        congrArg range (funext dD.curve_trace)
      _ = range (fun i => range (P.cuff i).curve) := perm.surjective.range_comp (fun i => range (P.cuff i).curve)
      _ = _ := P.frontier_census
  have hrcensus : range (fun i => range (dE.curves i).curve) =
      {T | ∃ x ∈ frontier U.kernel, connectedComponentIn (frontier U.kernel) x = T} := by
    calc
      range (fun i => range (dE.curves i).curve) = range (fun i => range (U.cuff (perm i)).curve) :=
        congrArg range (funext dE.curve_trace)
      _ = range (fun i => range (U.cuff i).curve) := perm.surjective.range_comp (fun i => range (U.cuff i).curve)
      _ = _ := U.frontier_census
  have hlen' (i : Fin 3) : (dD.curves i).length = (dE.curves i).length :=
    (dD.curve_length i).trans
      ((D.intrinsic_cuff_lengths_eq_of_cuff_lengths E hlen (inc.copy (j, c)).1 (perm i)).trans
        (dE.curve_length i).symm)
  obtain ⟨V, F, hF, hK, hcl, hcover, hlabels, _haxes, hboth⟩ :=
    original_given_peripheral_pairs_comparison_with_conjugacy P.model U.model P.kernel U.kernel
      P.kernel_isHyperbolicPairOfPants U.kernel_isHyperbolicPairOfPants hNEP hNEU hcoreP hcoreU
      dD.basis dE.basis (B 0) (B 1) (C 0) (C 1)
      (dD.basis_eq 0) (dD.basis_eq 1) (dE.basis_eq 0) (dE.basis_eq 1)
      dD.curves dE.curves dD.curve_simple dE.curve_simple hqinj hrinj hqcensus hrcensus hlen'
      dD.trace_sq dE.trace_sq dD.covers dE.covers
  refine ⟨V, F, hF, hK, hcl, ?_, hcover, hboth⟩
  intro i
  obtain ⟨k, rfl⟩ := perm.surjective i
  rw [← dD.curve_trace k, hlabels k, dE.curve_trace k]

end LowDimensionalTopology.Geometry.Teichmuller
