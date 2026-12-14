/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOuterPeripheral
public import LowDimensionalTopology.External.PaperLib.Topology.Circle.MapDegree

/-! Actual counterclockwise clocks on all three labelled boundary circles
of the original closed planar pants, with radial homotopies from the
existing genuine open annular and outer peripheral circles. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

def pantsClockPoint (i : Fin 3) (r : ℝ) (v : Circle) : ℂ :=
  if i = 0 then r • (Complex.I * (v : ℂ))
  else if i = 1 then -1 + r • (v : ℂ)
  else 1 - r • (v : ℂ)

theorem pantsClockPoint_closed (i : Fin 3) (r : ℝ)
    (hr : if i = 0 then (7 : ℝ) / 4 ≤ r ∧ r ≤ 2 else (1 : ℝ) / 2 ≤ r ∧ r ≤ 3 / 4)
    (v : Circle) : pantsClockPoint i r v ∈ pantsClosedPlanarRegion := by
  fin_cases i
  · change (7 : ℝ) / 4 ≤ r ∧ r ≤ 2 at hr
    have hs := pantsModel_norm_separation (pantsClockPoint 0 r v)
    have hn : ‖pantsClockPoint 0 r v‖ = r := by
      change ‖r • (Complex.I * (v : ℂ))‖ = r
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r),
        norm_mul, Complex.norm_I, v.norm_coe, one_mul, mul_one]
    change ‖pantsClockPoint 0 r v‖ ≤ 2 ∧
      (1 : ℝ) / 2 ≤ ‖pantsClockPoint 0 r v + 1‖ ∧
      (1 : ℝ) / 2 ≤ ‖pantsClockPoint 0 r v - 1‖
    rw [hn] at hs ⊢
    exact ⟨hr.2, by linarith [hs.1], by linarith [hs.2.1]⟩
  · change (1 : ℝ) / 2 ≤ r ∧ r ≤ 3 / 4 at hr
    have hs := pantsModel_norm_separation (pantsClockPoint 1 r v)
    have hn : ‖pantsClockPoint 1 r v + 1‖ = r := by
      have he : pantsClockPoint 1 r v + 1 = r • (v : ℂ) := by
        change (-1 : ℂ) + r • (v : ℂ) + 1 = r • (v : ℂ)
        abel
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r), v.norm_coe, mul_one]
    change ‖pantsClockPoint 1 r v‖ ≤ 2 ∧
      (1 : ℝ) / 2 ≤ ‖pantsClockPoint 1 r v + 1‖ ∧
      (1 : ℝ) / 2 ≤ ‖pantsClockPoint 1 r v - 1‖
    rw [hn] at hs ⊢
    exact ⟨by linarith [hs.1], hr.1, by linarith [hs.2.2]⟩
  · change (1 : ℝ) / 2 ≤ r ∧ r ≤ 3 / 4 at hr
    have hs := pantsModel_norm_separation (pantsClockPoint 2 r v)
    have hn : ‖pantsClockPoint 2 r v - 1‖ = r := by
      have he : pantsClockPoint 2 r v - 1 = -(r • (v : ℂ)) := by
        change (1 : ℂ) - r • (v : ℂ) - 1 = -(r • (v : ℂ))
        abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r),
        v.norm_coe, mul_one]
    change ‖pantsClockPoint 2 r v‖ ≤ 2 ∧
      (1 : ℝ) / 2 ≤ ‖pantsClockPoint 2 r v + 1‖ ∧
      (1 : ℝ) / 2 ≤ ‖pantsClockPoint 2 r v - 1‖
    rw [hn] at hs ⊢
    exact ⟨by linarith [hs.2.1], by linarith [hs.2.2], hr.1⟩

def pantsBoundaryClock (i : Fin 3) : C(Circle, pantsClosedPlanarRegion) where
  toFun v := ⟨pantsClockPoint i (if i = 0 then 2 else 1 / 2) v,
    pantsClockPoint_closed i _ (by split_ifs <;> norm_num) v⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold pantsClockPoint
    split_ifs <;> fun_prop

@[simp] theorem pantsBoundaryClock_zero (v : Circle) :
    (pantsBoundaryClock 0 v).val = (2 : ℝ) • (Complex.I * (v : ℂ)) := by simp [pantsBoundaryClock, pantsClockPoint]

@[simp] theorem pantsBoundaryClock_one (v : Circle) :
    (pantsBoundaryClock 1 v).val = -1 + ((1 : ℝ) / 2) • (v : ℂ) := by simp [pantsBoundaryClock, pantsClockPoint]

@[simp] theorem pantsBoundaryClock_two (v : Circle) :
    (pantsBoundaryClock 2 v).val = 1 - ((1 : ℝ) / 2) • (v : ℂ) := by simp [pantsBoundaryClock, pantsClockPoint]

def pantsRadialClockHomotopy (i : Fin 3) : C(I × Circle, pantsClosedPlanarRegion) where
  toFun sv := ⟨pantsClockPoint i
    (if i = 0 then 7 / 4 + (sv.1 : ℝ) / 4 else 3 / 4 - (sv.1 : ℝ) / 4) sv.2,
    pantsClockPoint_closed i _ (by
      split_ifs with h
      · exact ⟨by linarith [sv.1.property.1], by linarith [sv.1.property.2]⟩
      · exact ⟨by linarith [sv.1.property.2], by linarith [sv.1.property.1]⟩) sv.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold pantsClockPoint
    split_ifs <;> fun_prop

@[simp] theorem pantsRadialClockHomotopy_one (i : Fin 3) (v : Circle) :
    pantsRadialClockHomotopy i (1, v) = pantsBoundaryClock i v := by
  apply Subtype.ext
  fin_cases i <;> norm_num [pantsRadialClockHomotopy, pantsBoundaryClock, pantsClockPoint]

end LowDimensionalTopology.Geometry.Surfaces
