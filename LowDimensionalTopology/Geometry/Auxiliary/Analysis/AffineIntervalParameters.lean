module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

/-! The actual affine parameter of a nondegenerate closed subinterval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Auxiliary

theorem affineIntervalParameter_strictMono (a b : unitInterval) (hab : a < b)
    (σ : C(unitInterval, unitInterval))
    (hσ : ∀ t, (σ t : ℝ) = (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ)) : StrictMono σ := by
  intro u v huv
  change (σ u : ℝ) < (σ v : ℝ)
  rw [hσ u, hσ v]
  have habR : (a : ℝ) < (b : ℝ) := hab
  have huvR : (u : ℝ) < (v : ℝ) := huv
  nlinarith [mul_pos (sub_pos.mpr huvR) (sub_pos.mpr habR)]

theorem affineIntervalParameter_range (a b : unitInterval) (hab : a < b)
    (σ : C(unitInterval, unitInterval))
    (hσ : ∀ t, (σ t : ℝ) = (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ)) :
    range σ = Icc a b := by
  have hzero : σ 0 = a := Subtype.ext (by simpa using hσ 0)
  have hone : σ 1 = b := Subtype.ext (by simpa using hσ 1)
  have hm := affineIntervalParameter_strictMono a b hab σ hσ
  have himage := σ.continuous.continuousOn.image_Icc_of_monotoneOn
    (show (0 : unitInterval) ≤ 1 from zero_le_one) (hm.monotone.monotoneOn _)
  simpa only [← unitInterval.univ_eq_Icc, image_univ, hzero, hone] using himage

end LowDimensionalTopology.Geometry.Auxiliary
