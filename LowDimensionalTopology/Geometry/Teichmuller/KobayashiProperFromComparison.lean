/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.KobayashiThreeComparison
public import LowDimensionalTopology.Geometry.Teichmuller.LiteralKobayashiHyperbolicity

/-! Compact balls and sequence completeness for the literal Kobayashi chain distance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.KobayashiCore
open Surfaces Hyperbolic Filter Metric
open scoped ENNReal NNReal Complex.UnitDisc


variable {d : ℕ} {M : Type*} [MetricSpace M] [ConnectedSpace M] [ProperSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]

theorem compact_ball_of_comparison
    (h : ∀ x y : M, dist x y ≤ 3 * (kobayashiEDist (d := d) x y).toReal)
    (a : M) (r : ℝ) :
    IsCompact {y : M | (kobayashiEDist (d := d) a y).toReal ≤ r} := by
  have hc := (continuous_kobayashiEDist_toReal (d := d) (M := M)).comp
    (show Continuous (fun y : M => (a, y)) from continuous_const.prodMk continuous_id)
  refine (isCompact_closedBall a (3*r)).of_isClosed_subset (isClosed_le hc continuous_const) ?_
  intro y hy
  rw [mem_closedBall, dist_comm]
  exact (h a y).trans (mul_le_mul_of_nonneg_left hy (by norm_num))

theorem complete_of_comparison
    (h : ∀ x y : M, dist x y ≤ 3 * (kobayashiEDist (d := d) x y).toReal)
    (h' : ∀ x y : M, (kobayashiEDist (d := d) x y).toReal ≤ dist x y) :
    IsKobayashiComplete (d := d) (M := M) := by
  refine ⟨?_, fun s hs => ?_⟩
  · intro x y
    constructor
    · intro hz
      exact dist_eq_zero.mp (le_antisymm (by simpa only [hz, mul_zero] using h x y) dist_nonneg)
    · rintro rfl
      exact le_antisymm ((h' _ _).trans (dist_self _).le) ENNReal.toReal_nonneg
  have hcs : CauchySeq s := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := hs (ε/3) (by positivity)
    refine ⟨n, fun m hm k hk => ?_⟩
    linarith [h (s m) (s k), hn m hm k hk]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨y, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hy ε hε)
  exact ⟨n, fun k hk => (h' _ _).trans_lt (hn k hk)⟩

end LowDimensionalTopology.Geometry.Teichmuller.KobayashiCore
