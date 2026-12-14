/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CommonPerpendicularSignedClocks
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsSeamDistanceBounds

/-! Actual signed cuff clocks with the right-hexagon quantitative estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Subtracting one in the actual hexagon cosine rule yields the exact
coefficient, including the difference of the two half cuff lengths. -/
theorem cosh_seam_sub_one_eq_pantsSeamCoefficient {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hhex : Real.cosh d * Real.sinh a * Real.sinh b =
      Real.cosh c + Real.cosh a * Real.cosh b) :
    Real.cosh d - 1 = pantsSeamCoefficient a b c := by
  rw [pantsSeamCoefficient, eq_div_iff
    (mul_ne_zero (Real.sinh_pos_iff.mpr ha).ne' (Real.sinh_pos_iff.mpr hb).ne'),
    Real.cosh_sub]
  nlinarith

/-- Genuine common-perpendicular clocks obey the signed hexagon distance
law, and the same clocks obey the uniform two-sided piecewise linear bound. -/
theorem exists_pantsSeam_signed_clocks
    (L M K : HalfPlaneLine) (p q : ℍ) (a b c : ℝ)
    (hp : L.OrthogonalAt K p) (hq : M.OrthogonalAt K q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hhex : Real.cosh (dist p q) * Real.sinh a * Real.sinh b =
      Real.cosh c + Real.cosh a * Real.cosh b) :
    ∃ α β : ℝ → ℍ, IsHGeodesicParam α ∧ IsHGeodesicParam β ∧
      range α = L.carrier ∧ range β = M.carrier ∧ α 0 = p ∧ β 0 = q ∧
      (∀ x y : ℝ, Real.cosh (dist (α x) (β y)) = Real.cosh (x - y) +
        pantsSeamCoefficient a b c * Real.cosh x * Real.cosh y) ∧
      (∀ x y : ℝ, pantsSeamDistanceModel a b c x y ≤ dist (α x) (β y)) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ a → ε ≤ b → ∀ x y : ℝ,
        dist (α x) (β y) ≤ pantsSeamDistanceModel a b c x y + pantsSeamDistanceError ε) := by
  obtain ⟨α, β, hα, hβ, hαr, hβr, hα0, hβ0, hcos⟩ :=
    exists_commonPerpendicular_signed_clocks L M K p q hp hq
  have he := cosh_seam_sub_one_eq_pantsSeamCoefficient ha hb hhex
  have hcos' (x y : ℝ) := hcos x y
  simp only [he] at hcos'
  refine ⟨α, β, hα, hβ, hαr, hβr, hα0, hβ0, hcos', ?_, ?_⟩
  · intro x y
    exact pantsSeamDistanceModel_le ha hb hc dist_nonneg (hcos' x y)
  · intro ε hε hεa hεb x y
    exact pantsSeamDistance_le_model_add_error hε hεa hεb hc (hcos' x y)

end LowDimensionalTopology.Geometry.Hyperbolic
