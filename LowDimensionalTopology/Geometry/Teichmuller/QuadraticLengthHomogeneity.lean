module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticPiecewiseSmoothPath

/-! Homogeneity of quadratic length and its local geodesics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Multiplying a quadratic differential scales every admissible path length
by the square root of the absolute value of the multiplier. -/
theorem phiLengthOn_smul (q : X → ℂ → ℂ) (c : ℂ) (hc : c ≠ 0)
    {a b : X} (γ : Path a b) (s t : ℝ) :
    phiLengthOn (c • q) γ s t =
      ENNReal.ofReal (Real.sqrt ‖c‖) * phiLengthOn q γ s t := by
  have h0 : ENNReal.ofReal (Real.sqrt ‖c‖) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 (norm_pos_iff.2 hc)
  have htop : ENNReal.ofReal (Real.sqrt ‖c‖) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold phiLengthOn
  rw [ENNReal.mul_iInf_of_ne h0 htop]
  refine iInf_congr fun n => ?_
  rw [ENNReal.mul_iInf_of_ne h0 htop]
  refine iInf_congr fun τ => ?_
  rw [ENNReal.mul_iInf_of_ne h0 htop]
  refine iInf_congr fun x => ?_
  rw [ENNReal.mul_iInf_of_ne h0 htop]
  refine iInf_congr fun _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lintegral_const_mul' _ _ htop]
  refine lintegral_congr fun u => ?_
  simp only [phiDensity, Pi.smul_apply, smul_eq_mul, norm_mul]
  rw [Real.sqrt_mul (norm_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact mul_assoc _ _ _

theorem phiLengthPath_smul (q : X → ℂ → ℂ) (c : ℂ) (hc : c ≠ 0)
    {a b : X} (γ : Path a b) :
    phiLengthPath (c • q) γ =
      ENNReal.ofReal (Real.sqrt ‖c‖) * phiLengthPath q γ :=
  phiLengthOn_smul q c hc γ 0 1

theorem phiDistRS_smul (q : X → ℂ → ℂ) (c : ℂ) (hc : c ≠ 0) (a b : X) :
    phiDistRS (c • q) a b =
      ENNReal.ofReal (Real.sqrt ‖c‖) * phiDistRS q a b := by
  have h0 : ENNReal.ofReal (Real.sqrt ‖c‖) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 (norm_pos_iff.2 hc)
  unfold phiDistRS
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  exact iInf_congr fun γ => phiLengthPath_smul q c hc γ

/-- Nonzero complex rescaling preserves the original path and its clock. -/
theorem isPhiGeodesicRS_smul (q : X → ℂ → ℂ) (c : ℂ) (hc : c ≠ 0)
    {a b : X} {γ : Path a b} (hγ : IsPhiGeodesicRS q γ) :
    IsPhiGeodesicRS (c • q) γ := by
  intro τ hτ
  obtain ⟨δ, hδ, hshort⟩ := hγ τ hτ
  refine ⟨δ, hδ, ?_⟩
  intro s hs t ht h₁ h₂ h₃
  rw [phiLengthOn_smul q c hc, phiDistRS_smul q c hc, hshort s hs t ht h₁ h₂ h₃]

theorem isPhiGeodesicRS_smul_iff (q : X → ℂ → ℂ) (c : ℂ) (hc : c ≠ 0)
    {a b : X} {γ : Path a b} :
    IsPhiGeodesicRS (c • q) γ ↔ IsPhiGeodesicRS q γ := by
  constructor
  · intro hγ
    simpa only [inv_smul_smul₀ hc] using
      isPhiGeodesicRS_smul (c • q) c⁻¹ (inv_ne_zero hc) hγ
  · exact isPhiGeodesicRS_smul q c hc

end LowDimensionalTopology.Geometry.Teichmuller
