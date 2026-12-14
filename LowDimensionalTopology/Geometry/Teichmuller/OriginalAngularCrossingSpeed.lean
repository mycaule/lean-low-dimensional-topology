/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularClockContinuation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPantsHalfStrip

/-! A true geodesic crossing determines one outgoing speed. The incoming
bank has the opposite speed, including for different lifts of the same cuff. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)


variable {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (B : Deck) {x : ℝ} (hx : γ x ∈ range (stripClock B))
    (hne : range γ ≠ range (stripClock B))

/-- Use the side at any later time, here chosen to be one unit later. -/
def crossingSpeed (δ : ℝ → ℍ) (D : Deck) (a : ℝ) : ℝ :=
  stripSpeed (stripSide (D⁻¹ • δ (a + 1)))

include hγ hx hne in
theorem strip_crossing_ne {y : ℝ} (hy : y ≠ x) : (B⁻¹ • γ y).re ≠ 0 := by
  intro h
  exact hne (isHLine_eq_of_two_points hγ.2 (stripClock_isHGeodesicParam B).2
    (hγ.1.injective.ne hy) (mem_range_self _) (mem_range_self _) ((stripClock_iff _ _).mpr h) hx)

include hγ hx hne in
theorem strip_crossing_opposite {a b : ℝ} (ha : a < x) (hb : x < b) :
    stripSpeed (stripSide (B⁻¹ • γ a)) = -stripSpeed (stripSide (B⁻¹ • γ b)) := by
  have hcv : HConvex {z : ℍ | z.re < 0} := hReCutLt_hConvex 0
  have hcp : HConvex {z : ℍ | 0 < z.re} := by
    let m := metricProbe 1 1 zero_lt_one
    have hm : 0 < m.re := by norm_num [m, metricProbe]
    rw [← openHHalfPlane_vertical_gt 0 m hm]
    exact openHHalfPlane_hConvex _ _ hm.ne'
  have hseg : γ x ∈ closedHSegment (γ a) (γ b) := by
    rw [closedHSegment_param_Icc hγ (ha.trans hb).le]
    exact mem_image_of_mem _ ⟨ha.le, hb.le⟩
  have hh := (stripClock_iff _ _).mp hx
  have har := strip_crossing_ne hγ B hx hne ha.ne
  have hbr := strip_crossing_ne hγ B hx hne hb.ne'
  have hi : Isometry (fun z : ℍ => B⁻¹ • z) := isometry_smul ℍ B⁻¹
  rcases har.lt_or_gt with h | h <;> rcases hbr.lt_or_gt with k | k
  · exact False.elim ((show (B⁻¹ • γ x).re < 0 from
      (hcv.isometry_preimage hi) _ h _ k hseg).ne hh)
  · norm_num [stripSpeed, stripSide, h, not_lt.mpr k.le]
  · norm_num [stripSpeed, stripSide, not_lt.mpr h.le, k]
  · exact False.elim ((show 0 < (B⁻¹ • γ x).re from
      (hcp.isometry_preimage hi) _ h _ k hseg).ne' hh)

include hγ hx hne in
theorem strip_crossing_incoming {y : ℝ} (hy : y < x) :
    stripSpeed (stripSide (B⁻¹ • γ y)) = -crossingSpeed γ B x :=
  strip_crossing_opposite hγ B hx hne hy (lt_add_one _)

include hγ hx hne in
theorem strip_crossing_outgoing {y : ℝ} (hy : x < y) :
    stripSpeed (stripSide (B⁻¹ • γ y)) = crossingSpeed γ B x := by
  have h := strip_crossing_opposite hγ B hx hne (sub_one_lt x) hy
  exact neg_injective (h.symm.trans (strip_crossing_incoming hγ B hx hne (sub_one_lt x)))

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
