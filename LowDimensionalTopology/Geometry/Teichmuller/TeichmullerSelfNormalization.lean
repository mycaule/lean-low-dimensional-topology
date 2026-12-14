module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerCompositionMiddleDirection

/-! Area normalization for a self map with aligned quadratic directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X]

/-- On the same compact surface the proportionality between the terminal
and initial differentials is the actual axis stretch factor. -/
theorem teichmullerSelf_terminal_normalization
    {f : X ≃ₜ X} {q r : X → ℂ → ℂ} {k d : ℝ}
    (hf : IsTeichmullerMap f q r k) (hd : 0 < d) (hr : r = (d : ℂ) • q) :
    d = (1 + k) / (1 - k) := by
  have hK : 0 < (1 + k) / (1 - k) :=
    div_pos (by linarith [hf.k_nonneg]) (sub_pos.mpr hf.k_lt_one)
  have hscale : quadDiffNorm ((d : ℂ) • q) = ENNReal.ofReal d * quadDiffNorm q := by
    have h := s26_surfaceIntegral_smul q (fun _ _ => (1 : ℝ≥0∞)) (d : ℂ)
    simpa only [quadDiffNorm, Complex.norm_real, Real.norm_of_nonneg hd.le] using h
  have hprod : ENNReal.ofReal d * quadDiffNorm q =
      ENNReal.ofReal ((1 + k) / (1 - k)) * quadDiffNorm q := by
    rw [← hscale, ← hr]
    exact s26w_quadDiffNorm_teich hf
  have hq0 := s26_quadDiffNorm_pos hf.initial hf.initial_ne
  have hqtop := (s26_quadDiffNorm_lt_top hf.initial).ne
  have hreal := congrArg ENNReal.toReal hprod
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le,
    ENNReal.toReal_ofReal hK.le] at hreal
  exact mul_right_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hq0, hqtop⟩) hreal

/-- A sharp square fixes the initial and terminal directions of the
actual self map with the forced area normalization. -/
theorem teichmullerSelf_terminal_of_sharp_square
    {f : X ≃ₜ X} {q r w v : X → ℂ → ℂ} {k c : ℝ}
    (hf : IsTeichmullerMap f q r k)
    (hh : IsTeichmullerMap (f.trans f) w v c)
    (hk : 0 < k) (hc : c = (k + k) / (1 + k * k)) :
    r = (((1 + k) / (1 - k) : ℝ) : ℂ) • q := by
  obtain ⟨d, hd, hr⟩ := teichmullerComposition_middle_proportional hf hf hh hk hk hc
  rw [teichmullerSelf_terminal_normalization hf hd hr] at hr
  exact hr

end LowDimensionalTopology.Geometry.Teichmuller
