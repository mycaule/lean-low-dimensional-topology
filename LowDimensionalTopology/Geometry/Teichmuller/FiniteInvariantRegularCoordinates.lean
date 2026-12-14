/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermRegularDirection
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Data.Fin.Tuple.Basic

/-! Invertible affine coordinates adapted to a nonzero regular complex direction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

variable {n : ℕ}
local notation "E" => Fin (n + 1) → ℂ
local notation "B" => (Fin n → ℂ) × ℂ

/-- An explicit linear coordinate system whose distinguished axis is `v`. -/
def directionLinearEquiv (v : E) (j : Fin (n + 1)) (hv : v j ≠ 0) : B ≃ₗ[ℂ] E where
  toFun w := j.insertNth (w.2 * v j) (w.1 + w.2 • j.removeNth v)
  invFun x := (j.removeNth x - (x j / v j) • j.removeNth v, x j / v j)
  left_inv w := by
    apply Prod.ext <;> simp [hv]
  right_inv x := by
    ext i
    cases i using Fin.succAboveCases j <;> simp [hv, Fin.removeNth_apply]
  map_add' a b := by
    ext i
    cases i using Fin.succAboveCases j <;>
      simp [add_mul, add_smul, add_assoc, add_left_comm]
  map_smul' c a := by
    ext i
    cases i using Fin.succAboveCases j <;> simp [mul_add, mul_assoc]

@[simp] theorem directionLinearEquiv_axis (v : E) (j : Fin (n + 1)) (hv : v j ≠ 0) (t : ℂ) :
    directionLinearEquiv v j hv (0, t) = t • v := by
  ext i
  cases i using Fin.succAboveCases j <;> simp [directionLinearEquiv, Fin.removeNth_apply]

/-- A nonzero vector can be the last coordinate axis of actual affine coordinates. -/
theorem exists_affine_coordinates_for_direction (z v : E) (hv : v ≠ 0) :
    ∃ φ : B ≃ E, φ 0 = z ∧
      (∀ w, AnalyticAt ℂ φ w) ∧ (∀ x, AnalyticAt ℂ φ.symm x) ∧
      ∀ t : ℂ, φ (0, t) = z + t • v := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let L := (directionLinearEquiv v j hj).toContinuousLinearEquiv
  let φ : B ≃ E := L.toEquiv.trans (Equiv.addLeft z)
  have hφ (w : B) : φ w = z + L w := rfl
  have hφinv (x : E) : φ.symm x = L.symm (-z + x) := rfl
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · rw [hφ, map_zero, add_zero]
  · intro w
    exact analyticAt_const.add (L.toContinuousLinearMap.analyticAt w)
  · intro x
    have ht : AnalyticAt ℂ (fun y : E => -z + y) x := analyticAt_const.add analyticAt_id
    exact (L.symm.toContinuousLinearMap.analyticAt _).comp ht
  · intro t
    rw [hφ]
    congr 1
    exact directionLinearEquiv_axis v j hj t

/-- A nonzero analytic germ has a nonzero direction on which its germ remains nonzero. -/
theorem exists_nonzero_regular_direction {f : E → ℂ} {z : E}
    (hf : AnalyticAt ℂ f z) (hne : ¬ ∀ᶠ y in 𝓝 z, f y = 0) :
    ∃ v : E, v ≠ 0 ∧ ¬ ∀ᶠ t : ℂ in 𝓝 0, f (z + t • v) = 0 := by
  by_cases hz : f z = 0
  · obtain ⟨v, hv⟩ := exists_regular_direction_of_analytic_germ_ne_zero hf hne
    have hv0 : v ≠ 0 := by
      intro he
      simp only [he, smul_zero, add_zero, hz, ne_eq, not_true_eq_false] at hv
      exact (Filter.Eventually.exists hv).choose_spec
    refine ⟨v, hv0, fun hzero => ?_⟩
    obtain ⟨t, htzero, htne⟩ := ((hzero.filter_mono nhdsWithin_le_nhds).and hv).exists
    exact htne htzero
  · let v : E := Pi.single (0 : Fin (n + 1)) 1
    have hv : v ≠ 0 := by
      intro he
      have := congrFun he 0
      exact one_ne_zero (by simpa only [v, Pi.single_eq_same, Pi.zero_apply] using this)
    refine ⟨v, hv, fun hzero => hz ?_⟩
    simpa only [zero_smul, add_zero] using hzero.self_of_nhds

/-- Every nonzero analytic germ admits genuine invertible complex affine
coordinates in which the distinguished-variable analytic order is finite. -/
theorem exists_regular_affine_coordinates {f : E → ℂ} {z : E}
    (hf : AnalyticAt ℂ f z) (hne : ¬ ∀ᶠ y in 𝓝 z, f y = 0) :
    ∃ φ : B ≃ E, φ 0 = z ∧ AnalyticAt ℂ φ 0 ∧ AnalyticAt ℂ φ.symm z ∧
      ∃ d : ℕ, analyticOrderAt (fun t : ℂ => f (φ (0, t))) 0 = d := by
  obtain ⟨v, hv, hline⟩ := exists_nonzero_regular_direction hf hne
  obtain ⟨φ, hφ, hA, hAi, haxis⟩ := exists_affine_coordinates_for_direction z v hv
  refine ⟨φ, hφ, hA 0, hAi z, ?_⟩
  have horder : analyticOrderAt (fun t : ℂ => f (φ (0, t))) 0 ≠ ⊤ := by
    intro htop
    apply hline
    simpa only [haxis] using (analyticOrderAt_eq_top).mp htop
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp horder
  exact ⟨d, hd.symm⟩

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
