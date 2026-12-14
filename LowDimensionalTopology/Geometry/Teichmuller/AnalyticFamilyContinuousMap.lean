/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Topology.ContinuousMap.ContinuousMapZero
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Linear

/-! Evaluating analytic power series on continuous families over compact parameter spaces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily


variable {K E Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def applyFamily {n : ℕ} (p : E [×n]→L[ℂ] Y) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => C(K, E)) C(K, Y) where
  toFun v := ⟨fun x => p (fun i => v i x), p.cont.comp
    (continuous_pi fun i => (v i).continuous)⟩
  map_update_add' v i x y := by
    ext k
    change p (fun j => Function.update v i (x + y) j k) =
      p (fun j => Function.update v i x j k) + p (fun j => Function.update v i y j k)
    have he (a : C(K, E)) : (fun j => Function.update v i a j k) =
        Function.update (fun j => v j k) i (a k) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [he, he, he, ContinuousMap.add_apply, p.map_update_add]
  map_update_smul' v i a x := by
    ext k
    change p (fun j => Function.update v i (a • x) j k) =
      a • p (fun j => Function.update v i x j k)
    have he (b : C(K, E)) : (fun j => Function.update v i b j k) =
        Function.update (fun j => v j k) i (b k) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [he, he, ContinuousMap.smul_apply, p.map_update_smul]

theorem applyFamily_bound {n : ℕ} (p : E [×n]→L[ℂ] Y) (v : Fin n → C(K, E)) :
    ‖applyFamily p v‖ ≤ ‖p‖ * ∏ i, ‖v i‖ := by
  refine ((applyFamily p v).norm_le (by positivity)).mpr fun x =>
    (p.le_opNorm (fun i => v i x)).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => (v i).norm_coe_le_norm x)) (norm_nonneg _)

def onContinuousMaps (p : FormalMultilinearSeries ℂ E Y) :
    FormalMultilinearSeries ℂ C(K, E) C(K, Y) :=
  fun n => (applyFamily (p n)).mkContinuous ‖p n‖ (applyFamily_bound (p n))

theorem radius_onContinuousMaps (p : FormalMultilinearSeries ℂ E Y)
    {r : ℝ≥0} (h : r < p.radius) :
    (r : ℝ≥0∞) ≤ (onContinuousMaps (K := K) p).radius := by
  refine FormalMultilinearSeries.le_radius_of_summable _ <|
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (p.summable_norm_mul_pow h)
  exact mul_le_mul_of_nonneg_right ((applyFamily (K := K) (p n)).mkContinuous_norm_le (norm_nonneg (p n))
    (applyFamily_bound (p n))) (by positivity)

end LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily
