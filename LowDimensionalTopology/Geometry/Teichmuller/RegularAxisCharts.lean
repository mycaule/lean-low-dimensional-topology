module

public import LowDimensionalTopology.Geometry.Teichmuller.AxisTeichmullerDeformations

/-! Axis chart data on the regular locus, without a quasiconformality premise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u v w
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable {Z : Type w} [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- The actual regular-locus affine law; no assertion at a zero is assumed. -/
structure HasRegularAxisCharts (f : X ≃ₜ Y) (q : X → ℂ → ℂ)
    (r : Y → ℂ → ℂ) (K : ℝ) : Prop where
  regular_iff : ∀ p, IsRegularPoint q p ↔ IsRegularPoint r (f p)
  regular : ∀ p, IsRegularPoint q p →
    ∃ ζ η : ℂ → ℂ, IsNaturalParameterAt q p ζ ∧ IsNaturalParameterAt r (f p) η ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p), η (localMapExpr f p z) = axisStretch K (ζ z)

theorem IsAxisTeichmullerMap.regularCharts
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {K : ℝ}
    (hf : IsAxisTeichmullerMap f q r K) : HasRegularAxisCharts f q r K :=
  ⟨hf.regular_iff, hf.regular⟩

theorem HasRegularAxisCharts.anyInitialNaturalParameter
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {K : ℝ}
    (hf : HasRegularAxisCharts f q r K) (p : X) (hp : IsRegularPoint q p)
    {ζ : ℂ → ℂ} (hζ : IsNaturalParameterAt q p ζ) :
    ∃ η : ℂ → ℂ, IsNaturalParameterAt r (f p) η ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p), η (localMapExpr f p z) = axisStretch K (ζ z) := by
  obtain ⟨A, B, hA, hB, hrel⟩ := hf.regular p hp
  rcases eq25_3_natural_parameter_unique hA.1 hζ.1 hA.2.1 hζ.2.1
    hA.2.2.2 hζ.2.2.2 hp with hsign | hsign
  · exact ⟨B, hB, by filter_upwards [hrel, hsign] with z hz hs; simpa only [hs] using hz⟩
  · have hBn : IsNaturalParameterAt r (f p) (-B) := by
      refine ⟨hB.1.neg, by simp only [Pi.neg_apply, hB.2.1, neg_zero], ?_, ?_⟩
      · rw [deriv.neg]
        exact neg_ne_zero.mpr hB.2.2.1
      · filter_upwards [hB.2.2.2] with z hz
        rw [deriv.neg, neg_sq, hz]
    refine ⟨-B, hBn, ?_⟩
    filter_upwards [hrel, hsign] with z hz hs
    change -B (localMapExpr f p z) = axisStretch K (ζ z)
    rw [hs, axisStretch_neg] at hz
    simpa only [neg_neg] using congrArg (fun z : ℂ => -z) hz

theorem HasRegularAxisCharts.trans [IsManifold 𝓘(ℂ) ω X]
    [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
    {f : X ≃ₜ Y} {g : Y ≃ₜ Z} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    {s : Z → ℂ → ℂ} {K L : ℝ}
    (hf : HasRegularAxisCharts f q r K) (hg : HasRegularAxisCharts g r s L) :
    HasRegularAxisCharts (f.trans g) q s (L * K) := by
  refine ⟨fun p => (hf.regular_iff p).trans (hg.regular_iff (f p)), ?_⟩
  intro p hp
  obtain ⟨A, B, hA, hB, hrel⟩ := hf.regular p hp
  obtain ⟨C, hC, hrel'⟩ := hg.anyInitialNaturalParameter (f p) ((hf.regular_iff p).mp hp) hB
  refine ⟨A, C, hA, hC, ?_⟩
  filter_upwards [hrel, (localMapExpr_tendsto_center f p).eventually hrel',
    localMapExpr_trans_germ f g p] with z hz hz' heq
  rw [heq]
  change C (localMapExpr g (f p) (localMapExpr f p z)) = axisStretch (L * K) (A z)
  rw [hz', hz, axisStretch_mul]

theorem axisStretch_ofReal_mul (K a : ℝ) (z : ℂ) :
    axisStretch K ((a : ℂ) * z) = (a : ℂ) * axisStretch K z := by
  apply Complex.ext
  · simp
    ring
  · simp

theorem HasRegularAxisCharts.smul_positive
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {K c : ℝ}
    (hf : HasRegularAxisCharts f q r K) (hc : 0 < c) :
    HasRegularAxisCharts f ((c : ℂ) • q) ((c : ℂ) • r) K := by
  have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨fun p => ?_, ?_⟩
  · simpa only [IsRegularPoint, Pi.smul_apply, smul_eq_mul, ne_eq,
      mul_eq_zero, hcne, false_or] using hf.regular_iff p
  · intro p hp
    have hp' : IsRegularPoint q p := by
      simpa only [IsRegularPoint, Pi.smul_apply, smul_eq_mul, ne_eq,
        mul_eq_zero, hcne, false_or] using hp
    obtain ⟨A, B, hA, hB, hrel⟩ := hf.regular p hp'
    refine ⟨fun z => (Real.sqrt c : ℂ) * A z, fun z => (Real.sqrt c : ℂ) * B z,
      s26_isNaturalParameterAt_smul hA hc, s26_isNaturalParameterAt_smul hB hc, ?_⟩
    filter_upwards [hrel] with z hz
    rw [hz, axisStretch_ofReal_mul]

end LowDimensionalTopology.Geometry.Teichmuller
