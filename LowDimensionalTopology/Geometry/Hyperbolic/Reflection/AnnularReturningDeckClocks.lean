/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReturningSeamClocks
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.Transversals

/-! The returning reflected line is an actual deck translate of the same
original cuff, and both whole clocks project onto exactly that same cuff. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces

private theorem unit_circle_reflection_imaginary (u : ℝ) :
    (HalfPlaneLine.circle 0 1 zero_lt_one).reflection (imaginaryAxisParam u) = imaginaryAxisParam (-u) := by
  apply UpperHalfPlane.ext_re_im
  · change (circleReflection 0 1 zero_lt_one (imaginaryAxisParam u)).re = 0
    rw [circleReflection_re]
    change 0 + 1 ^ 2 * (0 - 0) / ((0 - 0) ^ 2 + (Real.exp u) ^ 2) = 0
    simp
  · change (circleReflection 0 1 zero_lt_one (imaginaryAxisParam u)).im = Real.exp (-u)
    rw [circleReflection_im, Real.exp_neg]
    change 1 ^ 2 * Real.exp u / ((0 - 0) ^ 2 + (Real.exp u) ^ 2) = (Real.exp u)⁻¹
    field_simp
    ring

/-- The literal return reflection is the literal second peripheral deck
word composed with reversal of the same original cuff clock. -/
theorem annularReturningCuffClock_eq_peripheral (E r x : ℝ) (hE : 1 < E) (hr : 0 < r) (u : ℝ) :
    annularReturningCuffClock r x hr u =
      annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr 1 • imaginaryAxisParam (-u) := by
  change (HalfPlaneLine.circle x r hr).reflection (imaginaryAxisParam u) =
    reflectionProductSL (HalfPlaneLine.circle x r hr) (HalfPlaneLine.circle 0 1 zero_lt_one) •
      imaginaryAxisParam (-u)
  rw [reflectionProductSL_action, unit_circle_reflection_imaginary, neg_neg]

/-- The returning clock is a genuine complete unit-speed geodesic clock. -/
theorem annularReturningCuffClock_isHGeodesicParam (r x : ℝ) (hr : 0 < r) :
    IsHGeodesicParam (annularReturningCuffClock r x hr) := by
  refine ⟨(HalfPlaneLine.reflection_isometry _).comp imaginaryAxisParam_isometry, ?_⟩
  change IsHalfPlaneHLine (range ((circleReflectionMatrix x r hr • · : ℍ → ℍ) ∘ imaginaryAxisParam))
  rw [range_comp]
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine imaginaryAxisParam_isHGeodesicParam.2
  rw [← hL]
  obtain ⟨N, hN⟩ := realGL_image_hLine (circleReflectionMatrix x r hr) L
  rw [hN]
  exact N.isHLine

/-- Its entire lift line is the actual deck translate of the original
vertical cuff line, with the same literal original peripheral matrix. -/
theorem annularReturningCuffClock_range (E r x : ℝ) (hE : 1 < E) (hr : 0 < r) :
    range (annularReturningCuffClock r x hr) =
      (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr 1 • · : ℍ → ℍ) ''
        (HalfPlaneLine.vertical 0).carrier := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨imaginaryAxisParam (-u), rfl, (annularReturningCuffClock_eq_peripheral E r x hE hr u).symm⟩
  · rintro ⟨w, hw, rfl⟩
    have he : imaginaryAxisParam (Real.log w.im) = w := by
      apply UpperHalfPlane.ext_re_im
      · exact hw.symm
      · exact Real.exp_log w.im_pos
    refine ⟨-Real.log w.im, ?_⟩
    rw [annularReturningCuffClock_eq_peripheral E r x hE hr, neg_neg, he]

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "D" => HalfPlaneFuchsianGroup.cayleyData (annularPairReflectionHalfPlaneData E r x hE hr hin hout)
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)

/-- The whole return clock projects onto the very same original cuff, with
no replacement of the covering projection or original marking. -/
theorem annularReturningCuffClock_projection (u : ℝ) :
    (M).halfPlaneCover (annularReturningCuffClock r x hr u) =
      (M).halfPlaneCover (imaginaryAxisParam (-u)) := by
  rw [annularReturningCuffClock_eq_peripheral E r x hE hr]
  exact annularPeripheralMatrix_original_cover_invariant E r x hE hr hin hout 1 _

theorem annularReturningCuffClock_projected_range :
    range (fun u => (M).halfPlaneCover (annularReturningCuffClock r x hr u)) =
      range (fun u => (M).halfPlaneCover (imaginaryAxisParam u)) := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨-u, (annularReturningCuffClock_projection E r x hE hr hin hout u).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨-u, ?_⟩
    simpa only [neg_neg] using annularReturningCuffClock_projection E r x hE hr hin hout (-u)

end LowDimensionalTopology.Geometry.Hyperbolic
