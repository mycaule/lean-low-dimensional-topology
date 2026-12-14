module

public import LowDimensionalTopology.Geometry.Teichmuller.AxisTeichmullerComposition

/-! Axis deformations exist for every positive axis factor on the actual source. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X]

/-- An expanding axis deformation, with its original initial differential. -/
theorem exists_axisDeformation_of_one_le {q : X → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hqne : q ≠ 0) {K : ℝ} (hK : 1 ≤ K) :
    ∃ (S : ClosedRS.{u}) (f : X ≃ₜ S.carrier) (r : S.carrier → ℂ → ℂ),
      IsAxisTeichmullerMap f q r K := by
  have hden : 0 < K + 1 := by linarith
  have hk0 : 0 ≤ (K - 1) / (K + 1) := div_nonneg (sub_nonneg.mpr hK) hden.le
  have hk1 : (K - 1) / (K + 1) < 1 := (div_lt_one hden).mpr (by linarith)
  obtain ⟨S, f, r, hf⟩ := exists_teichDeformation hq hqne hk0 hk1
  have hratio : (1 + (K - 1) / (K + 1)) / (1 - (K - 1) / (K + 1)) = K := by
    field_simp
    ring
  refine ⟨S, f, r, ?_⟩
  simpa only [hratio] using IsAxisTeichmullerMap.of_teichmuller (teichDeformation_isTeichmullerMap hf)

/-- Actual axis deformations exist in both directions, without changing the source marking. -/
theorem exists_axisDeformation {q : X → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hqne : q ≠ 0) {K : ℝ} (hK : 0 < K) :
    ∃ (S : ClosedRS.{u}) (f : X ≃ₜ S.carrier) (r : S.carrier → ℂ → ℂ),
      IsAxisTeichmullerMap f q r K := by
  by_cases hK1 : 1 ≤ K
  · exact exists_axisDeformation_of_one_le hq hqne hK1
  · have hinv : 1 ≤ K⁻¹ := (one_le_inv₀ hK).mpr (le_of_lt (lt_of_not_ge hK1))
    obtain ⟨S, f, r, hf⟩ := exists_axisDeformation_of_one_le
      ((holQuadDiffSubmodule X).neg_mem hq) (neg_ne_zero.mpr hqne) hinv
    refine ⟨S, f, (I / ((K⁻¹ : ℝ) : ℂ)) ^ 2 • r, ?_⟩
    simpa only [I_sq, neg_one_smul, neg_neg, inv_inv] using hf.rotate

end LowDimensionalTopology.Geometry.Teichmuller
