/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.KobayashiCenteredCost
public import LowDimensionalTopology.Geometry.Teichmuller.LiteralKobayashiRealContinuity

/-! A quantitative lower bound for the genuine finite-chain Kobayashi distance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.KobayashiCore
open Surfaces Hyperbolic Filter Metric
open scoped ENNReal NNReal Complex.UnitDisc


local notation "Δ" => extendedUnitDisc

variable {d : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]

/-- The local centered estimate suffices for every chain of holomorphic disks. -/
theorem edist_le_three_mul_kobayashi
    (h : let := discRiemannSurface.toRiemannAtlas.toChartedSpace
      ∀ f : Δ → M, ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω f → ∀ a b : Δ,
        let D := discPathDist (discFiniteHomeomorph a) (discFiniteHomeomorph b)
        radius D < 1/3 → dist (f a) (f b) ≤ cost D)
    (a b : M) : edist a b ≤ 3 * kobayashiEDist (d := d) a b := by
  have hlink (x y : M) : edist x y / 3 ≤ oneDiskEDist (d := d) x y := by
    let := discRiemannSurface.toRiemannAtlas.toChartedSpace
    unfold oneDiskEDist
    refine le_iInf fun f => le_iInf fun hf => le_iInf fun u =>
      le_iInf fun v => le_iInf fun hu => le_iInf fun hv => ?_
    let D : Δ → 𝔻 := discFiniteHomeomorph
    change edist x y / 3 ≤ discPathEDist (D u) (D v)
    rw [← hu, ← hv, edist_dist, discPathEDist_eq_halfPlane, piecewisePathEDist_eq_metric,
      ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm]
    have hd := disk_global_three f (h f hf) u v
    change dist (f u) (f v) ≤ 3 * discPathDist (D u) (D v) at hd
    rw [discPathDist_eq_halfPlane] at hd
    simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal hd
  have hchain (n : ℕ) (s : Fin (n+2) → M) :
      edist (s 0) (s (Fin.last (n+1))) / 3 ≤
        ∑ i : Fin (n+1), oneDiskEDist (d := d) (s i.castSucc) (s i.succ) := by
    induction n with
    | zero =>
      rw [Fin.sum_univ_one]
      exact hlink (s 0) (s 1)
    | succ n ih =>
      let t : Fin (n+2) → M := fun i => s i.castSucc
      rw [Fin.sum_univ_castSucc]
      have htri := ENNReal.div_le_div_right
        (edist_triangle (s 0) (t (Fin.last (n+1))) (s (Fin.last (n+2)))) 3
      rw [ENNReal.add_div] at htri
      exact htri.trans (add_le_add (ih t) (hlink _ _))
  rw [mul_comm, ← ENNReal.div_le_iff (by norm_num) (by norm_num)]
  refine le_iInf fun n => le_iInf fun s => le_iInf fun h0 => le_iInf fun h1 => ?_
  rw [← h0, ← h1]
  exact hchain n s

end LowDimensionalTopology.Geometry.Teichmuller.KobayashiCore
