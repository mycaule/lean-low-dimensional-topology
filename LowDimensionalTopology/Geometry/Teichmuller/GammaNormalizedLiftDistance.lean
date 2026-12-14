/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.GammaCoefficientHolomorphicDisk
public import Mathlib.Analysis.Complex.Schwarz

/-! The rigorous distance consequence of a global normalized coefficient
lift. The existence of such lifts for arbitrary holomorphic disks is a
separate holomorphic-motion theorem; local sections do not supply it. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Metric Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces LiZhongQC GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

local notation "hfree" => s27g_actsFreely hp
local notation "hP" => canonicalHandleGroupPresentation g
local notation "E" => sourceGammaEquiv R hg hR hP hΓ hfree hp
local notation "o" => TeichGamma.origin Γ

include R hg hR hΓ hp in
/-- The actual coefficient realization gives its original full-log upper
bound, independently of extremality or a selected coordinate section. -/
theorem gamma_origin_projection_distance_le (μ : Ball Γ) :
    2 * teichDistanceGamma o (gammaCoefficientProjectionBall μ) ≤
      Real.log ((1 + ‖μ.val‖) / (1 - ‖μ.val‖)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  obtain ⟨m, hK, _, hm⟩ := exists_coefficientProjectionBall_realization R hg hR hP hΓ hfree hp μ
  rw [toSource_coefficientProjectionBall] at hm
  have hm' : E (gammaCoefficientProjectionBall μ) = (Quot.mk _ m : TeichSpace X) := hm
  have hK' : IsKQCRS m.marking ((1 + ‖μ.val‖) / (1 - ‖μ.val‖)) := hK
  let m₀ := (MarkedRiemannSurface.refl R).toSource
  have ho : E o = (Quot.mk _ m₀ : TeichSpace X) := sourceGammaEquiv_origin R hg hR hP hΓ hfree hp
  have hdist : 2 * teichDistanceGamma o (gammaCoefficientProjectionBall μ) =
      QCBookMetric.bookDistance (Quot.mk _ m₀ : TeichSpace X) (Quot.mk _ m) := by
    calc
      _ = 2 * teichDistance (E o) (E (gammaCoefficientProjectionBall μ)) :=
        congrArg (fun r : ℝ => 2 * r) (sourceGammaEquiv_distance R hg hR hP hΓ hfree hp _ _)
      _ = QCBookMetric.bookDistance (E o) (E (gammaCoefficientProjectionBall μ)) :=
        (QCBookMetric.bookDistance_eq_two_mul _ _).symm
      _ = _ := congrArg₂ QCBookMetric.bookDistance ho hm'
  have hmem : Real.log (maxDilatationRS m.marking).toReal ∈
      QCBookMetric.admissibleLogDilatations (Quot.mk _ m₀ : TeichSpace X) (Quot.mk _ m) :=
    ⟨m₀, m, m.marking, rfl, rfl, m.qc, ContinuousMap.Homotopic.refl _, rfl⟩
  have hbook := csInf_le (QCBookMetric.admissibleLogDilatations_bddBelow _ _) hmem
  have hratio : 0 ≤ (1 + ‖μ.val‖) / (1 - ‖μ.val‖) :=
    div_nonneg (by positivity) (sub_pos.mpr (Ball.norm_lt_one μ)).le
  have hmax : (maxDilatationRS m.marking).toReal ≤ (1 + ‖μ.val‖) / (1 - ‖μ.val‖) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (maxDilatationRS_le hK')
    simpa only [ENNReal.toReal_ofReal hratio] using h
  rw [hdist]
  exact hbook.trans (Real.log_le_log
    (zero_lt_one.trans_le (s29_m_one_le_toReal m.qc)) hmax)

private theorem logFraction_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    Real.log ((1 + r) / (1 - r)) ≤ Real.log ((1 + s) / (1 - s)) := by
  have hr1 : r < 1 := hrs.trans_lt hs
  apply Real.log_le_log (div_pos (by linarith) (by linarith))
  apply (div_le_div_iff₀ (by linarith : 0 < 1 - r) (by linarith : 0 < 1 - s)).mpr
  nlinarith

include R hg hR hΓ hp in
/-- Banach-valued Schwarz bounds every actual normalized holomorphic
coefficient lift, and its projected original Teichmuller distance. -/
theorem gamma_normalizedHolomorphicLift_distance_bound
    (μ : ℂ → Space Γ) (hhol : DifferentiableOn ℂ μ (ball 0 1))
    (hzero : μ 0 = 0) (hball : ∀ z ∈ ball (0 : ℂ) 1, ‖μ z‖ < 1)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    2 * teichDistanceGamma o
        (gammaCoefficientProjectionBall (⟨μ z, mem_ball_zero_iff.mpr (hball z hz)⟩ : Ball Γ)) ≤
      Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  have hnorm : ‖μ z‖ ≤ ‖z‖ := Complex.norm_le_norm_of_mapsTo_ball hhol
    (fun w hw => mem_closedBall_zero_iff.mpr (hball w hw).le) hzero (mem_ball_zero_iff.mp hz)
  exact (gamma_origin_projection_distance_le R hg hR hΓ hp _).trans
    (logFraction_mono (norm_nonneg _) hnorm (mem_ball_zero_iff.mp hz))

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
