/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyEvaluation
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Restriction of a jointly analytic germ to a continuous family on small circles. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "S" => sphere (0 : ℂ)

def constantFamily (K : Type) [TopologicalSpace K] [CompactSpace K] :
    E →L[ℂ] C(K, E) :=
  (show E →ₗ[ℂ] C(K, E) from
    { toFun := ContinuousMap.const K
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 (fun x => by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl)

theorem analytic_circle_family {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, 0 < R → R < r →
      ∃ F : E → C(S R, ℂ), AnalyticAt ℂ F 0 ∧
        ∀ᶠ y in 𝓝 (0 : E), ∀ w : S R, F y w = f (y, w.val) := by
  obtain ⟨r, hr, he⟩ := exists_analytic_evaluation hf
  refine ⟨r, hr, ?_⟩
  intro R _ hR
  obtain ⟨A, ha, heq⟩ := he (S R)
  let P : E →L[ℂ] C(S R, E × ℂ) :=
    (constantFamily (S R)).comp (ContinuousLinearMap.inl ℂ E ℂ)
  let Z : C(S R, E × ℂ) := ⟨fun w => (0, w.val), continuous_const.prodMk continuous_subtype_val⟩
  let L := fun y => P y + Z
  have hl (y : E) (w : S R) : L y w = (y, w.val) := by
    change (y, (0 : ℂ)) + (0, w.val) = _
    simp
  have h0 : L 0 ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right, ContinuousMap.norm_lt_iff _ hr]
    intro w
    have hw : ‖w.val‖ = R := by simpa only [mem_sphere, dist_zero_right] using w.property
    rw [hl, Prod.norm_def, norm_zero, hw]
    exact max_lt hr hR
  have hL : AnalyticAt ℂ L 0 := (P.analyticAt 0).add analyticAt_const
  refine ⟨A ∘ L, (ha _ h0).comp hL, ?_⟩
  filter_upwards [hL.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h0)] with y hy w
  exact (heq (L y) hy w).trans (congrArg f (hl y w))

end LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily
