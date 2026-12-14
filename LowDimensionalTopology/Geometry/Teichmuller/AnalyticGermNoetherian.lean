/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermIdealDivision
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermWeierstrass
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantRegularCoordinates

/-! Noetherianity of convergent complex analytic germs, by induction on the number of coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm


theorem analyticGerms_noetherian {n : ℕ} (z : Fin n → ℂ) :
    IsNoetherianRing (analyticGerms z) := by
  induction n with
  | zero => exact noetherian_zero_dimensional z
  | succ n ih =>
    let : IsNoetherianRing (analyticGerms (0 : Fin n → ℂ)) := ih 0
    apply (isNoetherianRing_iff_ideal_fg _).mpr
    intro J
    by_cases hJ : J = ⊥
    · rw [hJ]
      exact Submodule.fg_bot
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    obtain ⟨f, hf, rfl⟩ := analyticGerms_rep a
    have hne : ¬ ∀ᶠ y in 𝓝 z, f y = 0 :=
      fun h => ha0 (Subtype.ext (Germ.coe_eq.mpr h))
    obtain ⟨φ, h0, hφ, hi, d, hd⟩ := exists_regular_affine_coordinates hf hne
    exact ideal_fg_of_coordinate_division hf J ha φ h0 hφ hi d
      (analytic_weierstrass_division (hf.comp_of_eq hφ h0) hd)

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
