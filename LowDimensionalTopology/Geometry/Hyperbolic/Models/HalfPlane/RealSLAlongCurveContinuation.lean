/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.ConformalTypes
public import Mathlib.Topology.LocallyConstant.Basic

/-! Local positive real Mobius actions along one injective real curve continue
to one global action. The original real parameter is retained throughout. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem realSLMobius_eq_of_curve_germ (γ : ℝ → ℍ)
    (hγ : Function.Injective γ) (A B : SL(2, ℝ)) {t : ℝ}
    (h : (fun s => A • γ s) =ᶠ[𝓝 t] (fun s => B • γ s)) :
    realSLMobius A = realSLMobius B := by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp h
  have hleft : t - ε / 2 ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hright : t + ε / 2 ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hinj : Function.Injective (fun s => ((γ s : ℂ) : Mobius.ExtendedComplex)) :=
    OnePoint.coe_injective.comp (UpperHalfPlane.coe_injective.comp hγ)
  apply Mobius.mobius_eq_of_agree_triple _ _
    ((γ (t - ε / 2) : ℂ) : Mobius.ExtendedComplex)
    ((γ t : ℂ) : Mobius.ExtendedComplex)
    ((γ (t + ε / 2) : ℂ) : Mobius.ExtendedComplex)
  · exact ⟨hinj.ne (by linarith), hinj.ne (by linarith), hinj.ne (by linarith)⟩
  · simpa only [realSLMobius_action] using congrArg
      (fun z : ℍ => ((z : ℂ) : Mobius.ExtendedComplex)) (he hleft)
  · simpa only [realSLMobius_action] using congrArg
      (fun z : ℍ => ((z : ℂ) : Mobius.ExtendedComplex)) h.eq_of_nhds
  · simpa only [realSLMobius_action] using congrArg
      (fun z : ℍ => ((z : ℂ) : Mobius.ExtendedComplex)) (he hright)

/-- Along one injective curve, all local real Mobius formulas are the SAME
global action, retaining any chosen matrix at the original parameter anchor. -/
theorem realSL_along_curve_eq_of_germs (γ F : ℝ → ℍ)
    (hγ : Function.Injective γ)
    (hF : ∀ t, ∃ A : SL(2, ℝ), (fun s => A • γ s) =ᶠ[𝓝 t] F)
    {t : ℝ} (A : SL(2, ℝ)) (hA : (fun s => A • γ s) =ᶠ[𝓝 t] F) :
    ∀ s, A • γ s = F s := by
  let G : ℝ → Mobius.complexMobiusGroup := fun s => realSLMobius (hF s).choose
  have hlocal : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have hopen : IsOpen {u : ℝ | (fun v => (hF s).choose • γ v) =ᶠ[𝓝 u] F} :=
      isOpen_setOfPred_eventually_nhds
    filter_upwards [hopen.mem_nhds (hF s).choose_spec] with u hu
    exact realSLMobius_eq_of_curve_germ γ hγ _ _ ((hF u).choose_spec.trans hu.symm)
  have hanchor : realSLMobius A = G t :=
    realSLMobius_eq_of_curve_germ γ hγ _ _ (hA.trans (hF t).choose_spec.symm)
  intro s
  have heq : realSLMobius A = realSLMobius (hF s).choose :=
    hanchor.trans (hlocal.apply_eq_of_preconnectedSpace t s)
  have hact := congrArg (fun g : Mobius.complexMobiusGroup =>
    g.val ((γ s : ℂ) : Mobius.ExtendedComplex)) heq
  rw [realSLMobius_action, realSLMobius_action] at hact
  exact (UpperHalfPlane.coe_injective (OnePoint.coe_injective hact)).trans
    (hF s).choose_spec.eq_of_nhds

/-- Local actual Mobius formulas along the original injective real curve
produce one determinant-one matrix, without a change of parameter. -/
theorem exists_realSL_along_curve_eq_of_germs (γ F : ℝ → ℍ)
    (hγ : Function.Injective γ)
    (hF : ∀ t, ∃ A : SL(2, ℝ), (fun s => A • γ s) =ᶠ[𝓝 t] F) :
    ∃ A : SL(2, ℝ), ∀ s, A • γ s = F s := by
  obtain ⟨A, hA⟩ := hF 0
  exact ⟨A, realSL_along_curve_eq_of_germs γ F hγ hF A hA⟩

end LowDimensionalTopology.Geometry.Hyperbolic
