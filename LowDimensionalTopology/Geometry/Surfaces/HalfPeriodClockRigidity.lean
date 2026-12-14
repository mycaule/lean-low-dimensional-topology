module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! An actual phase-square law lifts to a real half-period identity.
For a continuous family on a connected domain the same integer works
everywhere; no modulus or principal-argument replacement is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A phase of order at most two is exactly an integral half-period
displacement in the given positive full real clock. -/
theorem exists_int_half_period_of_exp_sq_eq_one
    (L δ : ℝ) (hL : 0 < L) (h : Circle.exp (2 * Real.pi / L * δ) ^ 2 = 1) :
    ∃ m : ℤ, δ = (m : ℝ) / 2 * L := by
  have he : Circle.exp (2 * (2 * Real.pi / L * δ)) = 1 := by
    rw [two_mul, Circle.exp_add, ← pow_two]
    exact h
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp he
  have hform : 2 * (2 * Real.pi / L * δ) = (4 * Real.pi * δ) / L := by ring
  rw [hform] at hm
  refine ⟨m, ?_⟩
  apply mul_left_cancel₀ (show 4 * Real.pi ≠ 0 by positivity)
  calc
    4 * Real.pi * δ = (m : ℝ) * (2 * Real.pi) * L := (div_eq_iff hL.ne').mp hm
    _ = 4 * Real.pi * ((m : ℝ) / 2 * L) := by ring

/-- Pointwise integral half-period displacements of continuous real clocks
have one constant integer on a connected parameter domain. -/
theorem exists_const_int_half_period_of_continuous
    {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    (L δ : Y → ℝ) (hL : Continuous L) (hδ : Continuous δ)
    (hpos : ∀ y, 0 < L y) (hhalf : ∀ y, ∃ m : ℤ, δ y = (m : ℝ) / 2 * L y) (y₀ : Y) :
    ∃ m : ℤ, ∀ y, δ y = (m : ℝ) / 2 * L y := by
  let f : Y → ℝ := fun y => 4 * Real.pi * δ y / L y
  have hf : Continuous f :=
    (continuous_const.mul hδ).div hL (fun y => (hpos y).ne')
  have he (y : Y) : Circle.exp (f y) = 1 := by
    obtain ⟨m, hm⟩ := hhalf y
    have hfm : f y = (m : ℝ) * (2 * Real.pi) := by
      dsimp only [f]
      rw [hm]
      field_simp [(hpos y).ne']
      ring
    rw [hfm]
    exact Circle.exp_int_mul_two_pi m
  obtain ⟨m, hm⟩ := hhalf y₀
  refine ⟨m, fun y => ?_⟩
  have hconst := Circle.isCoveringMap_exp.const_of_comp hf
    (fun a b => (he a).trans (he b).symm) y y₀
  have hbase : f y₀ = (m : ℝ) * (2 * Real.pi) := by
    dsimp only [f]
    rw [hm]
    field_simp [(hpos y₀).ne']
    ring
  have hrel : 4 * Real.pi * δ y / L y = (m : ℝ) * (2 * Real.pi) := hconst.trans hbase
  apply mul_left_cancel₀ (show 4 * Real.pi ≠ 0 by positivity)
  calc
    4 * Real.pi * δ y = (m : ℝ) * (2 * Real.pi) * L y := (div_eq_iff (hpos y).ne').mp hrel
    _ = 4 * Real.pi * ((m : ℝ) / 2 * L y) := by ring

end LowDimensionalTopology.Geometry.Surfaces
