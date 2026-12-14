module

public import LowDimensionalTopology.Geometry.Teichmuller.RiemannianConformality
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The local analytic alternative for a real conformal map

Continuity of the nonzero real Jacobian fixes its sign near the point.
The positive branch satisfies the Cauchy–Riemann equations; precomposition
with conjugation gives the same result for the negative branch. No global
orientation assumption is imposed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller

private theorem analyticAt_of_locally_conformal_of_jacobian_pos
    {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z)
    (hc : ∀ᶠ w in 𝓝 z, IsConformalMap (fderiv ℝ F w))
    (hJ : 0 < realJacobian F z) : AnalyticAt ℂ F z := by
  have hD : ContinuousAt (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hdet : ContinuousAt (realJacobian F) z :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hD
  have hpos : ∀ᶠ w in 𝓝 z, 0 < realJacobian F w :=
    hdet.preimage_mem_nhds (isOpen_Ioi.mem_nhds hJ)
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hF.eventually (by simp), hc, hpos] with w hw hcw hpw
  exact complexDifferentiableAt_of_inner_scaling (hw.differentiableAt two_ne_zero) hpw
    ((isConformalMap_iff _).mp hcw)

/-- A C² map whose real differential is conformal near a point is locally
holomorphic or locally antiholomorphic there. Both orientations are retained. -/
theorem analyticAt_or_analyticAt_comp_conj_of_locally_conformal
    {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z)
    (hc : ∀ᶠ w in 𝓝 z, IsConformalMap (fderiv ℝ F w)) :
    AnalyticAt ℂ F z ∨ AnalyticAt ℂ (F ∘ conj) (conj z) := by
  have hJne : realJacobian F z ≠ 0 := by
    intro hzero
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero)
      (LinearMap.ker_eq_bot.mpr hc.self_of_nhds.injective)
  rcases lt_or_gt_of_ne hJne with hneg | hpos
  · right
    let G : ℂ → ℂ := F ∘ conj
    have hF' : ContDiffAt ℝ 2 F (conj (conj z)) := by
      simpa only [Complex.conj_conj] using hF
    have hG : ContDiffAt ℝ 2 G (conj z) :=
      hF'.comp (conj z) Complex.conjCLE.contDiff.contDiffAt
    have hDG (w : ℂ) : fderiv ℝ G w =
        (fderiv ℝ F (conj w)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
      Complex.conjCLE.comp_right_fderiv
    have hconj : ContinuousAt (conj : ℂ → ℂ) (conj z) :=
      Complex.continuous_conj.continuousAt
    have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z)) (𝓝 z) := by
      simpa only [Complex.conj_conj] using hconj.tendsto
    have hcG : ∀ᶠ w in 𝓝 (conj z), IsConformalMap (fderiv ℝ G w) := by
      filter_upwards [ht hc] with w hw
      rw [hDG]
      exact hw.comp isConformalMap_conj
    have hdetConj : ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).det = -1 := by
      change Complex.conjAe.toLinearEquiv.toLinearMap.det = -1
      exact Complex.det_conjAe
    have hJG : realJacobian G (conj z) = -realJacobian F z := by
      unfold realJacobian
      rw [hDG]
      change (((fderiv ℝ F (conj (conj z))) : ℂ →ₗ[ℝ] ℂ).comp
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det = _
      rw [LinearMap.det_comp, Complex.conj_conj, hdetConj, mul_neg_one]
    exact analyticAt_of_locally_conformal_of_jacobian_pos hG hcG
      (by rw [hJG]; exact neg_pos.mpr hneg)
  · exact Or.inl (analyticAt_of_locally_conformal_of_jacobian_pos hF hc hpos)

end LowDimensionalTopology.Geometry.Teichmuller
