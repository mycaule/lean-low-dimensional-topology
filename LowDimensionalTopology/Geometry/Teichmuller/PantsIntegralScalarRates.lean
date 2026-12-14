/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsLatticeLogRate

/-! Half-integral rates of the exact positive seam and return coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Hyperbolic

def PantsHalfIntegral (a : ℝ) : Prop := ∃ m : ℤ, a = (m : ℝ) * (1 / 2)

namespace PantsHalfIntegral
variable {a b : ℝ}
theorem sub (ha : PantsHalfIntegral a) (hb : PantsHalfIntegral b) : PantsHalfIntegral (a - b) := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  exact ⟨m - n, by push_cast; ring⟩
theorem neg (ha : PantsHalfIntegral a) : PantsHalfIntegral (-a) := by
  obtain ⟨m, rfl⟩ := ha
  exact ⟨-m, by push_cast; ring⟩
theorem cosh (ha : PantsHalfIntegral a) :
    PantsLatticeLogRate (1/2) (fun t => Real.cosh (a * t.val)) := by
  obtain ⟨m, rfl⟩ := ha
  exact PantsLatticeLogRate.cosh (by norm_num) m
theorem sinh (ha : PantsHalfIntegral a) (hp : 0 < a) :
    PantsLatticeLogRate (1/2) (fun t => Real.sinh (a * t.val)) := by
  obtain ⟨m, rfl⟩ := ha
  exact PantsLatticeLogRate.sinh m hp
theorem exponential (ha : PantsHalfIntegral a) :
    PantsLatticeLogRate (1/2) (fun t => Real.exp (a * t.val)) := by
  obtain ⟨m, rfl⟩ := ha
  exact PantsLatticeLogRate.exponential _ m
end PantsHalfIntegral

theorem pantsSeamCoefficient_half_logRate {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : PantsHalfIntegral a) (hB : PantsHalfIntegral b) (hC : PantsHalfIntegral c) :
    PantsLatticeLogRate (1/2) (fun t => pantsSeamCoefficient (a * t.val) (b * t.val) (c * t.val)) := by
  have hh := ((hC.cosh).add (by norm_num) (hA.sub hB).cosh).div ((hA.sinh ha).mul (hB.sinh hb))
  apply hh.congr
  intro t
  unfold pantsSeamCoefficient
  rw [sub_mul]

theorem pantsReturnWeight_half_logRate {a b c s : ℝ} (ha : 0 < a)
    (hA : PantsHalfIntegral a) (hB : PantsHalfIntegral b) (hC : PantsHalfIntegral c)
    (hS : PantsHalfIntegral s) :
    PantsLatticeLogRate (1/2) (fun t => pantsReturnWeight (a * t.val) (b * t.val) (c * t.val) (s * t.val)) := by
  have hh := (hC.cosh.add (by norm_num) (hS.exponential.mul hB.cosh)).div
    ((PantsLatticeLogRate.constant (1/2) 2 (by norm_num)).mul (hA.sinh ha))
  exact hh

end LowDimensionalTopology.Geometry.Teichmuller
