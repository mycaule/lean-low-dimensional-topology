/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalLegendreIntegral
public import LowDimensionalTopology.Geometry.Surfaces.LegendreCompactRealization
public import LowDimensionalTopology.Geometry.Surfaces.LegendreReciprocal

/-! The actual compact Legendre curve realizes the normalized elliptic integral. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces


open Legendre

/-- All four ramification points, including the original point at infinity,
are regular for the holomorphic differential extending dz/w. -/
theorem originalLegendreAlgebraicRealization_proved :
    Unproved.Surfaces.OriginalLegendreAlgebraicRealization := by
  intro l
  refine realization_of_reciprocal ⟨reciprocal l, reciprocal_involutive l, ?_,
    reciprocal_coe_of_fst_ne_zero l⟩
  intro a ha
  rw [eq_zeroPoint_of_projection_zero l a ha, reciprocal_zeroPoint]

/-- Values of the integral along *all* paths from infinity form one coset
of the actual period subgroup on this compact cubic. -/
theorem originalEllipticIntegral_values_eq_period_coset_proved
    (l : LegendreParameter) {p : LegendreCompactCurve l}
    (γ₀ : Path (OnePoint.infty : LegendreCompactCurve l) p) :
    let h := originalLegendreAlgebraicRealization_proved
    Set.range (fun γ : Path (OnePoint.infty : LegendreCompactCurve l) p => originalEllipticIntegral h l γ) =
      (fun z : ℂ => originalEllipticIntegral h l γ₀ + z) '' (originalEllipticPeriods h l : Set ℂ) :=
  originalEllipticIntegral_values_eq_period_coset originalLegendreAlgebraicRealization_proved l γ₀


end LowDimensionalTopology.Geometry.Surfaces
