/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CoshMeanScaleSigns
public import Mathlib.Topology.Order.IntermediateValue

/-! The unique positive root of a nondegenerate cosine mean varies
continuously with the four original coefficients. Opposite strict signs
construct a nearby root by the intermediate value theorem; uniqueness
identifies it with the actual specified positive root. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

/-- Absolute common length scale is continuous wherever an actual cosine
recurrence is nondegenerate. No prior boundedness of the scales is assumed. -/
theorem continuousAt_coshMean_positive_root
    {Y : Type*} [TopologicalSpace Y]
    (A B C D ρ : Y → ℝ) (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D)
    (hρ : ∀ y, 0 < ρ y) (hroot : ∀ y, coshMeanDifference (A y) (B y) (C y) (D y) (ρ y) = 0)
    (p : Y) (hspread : max |A p| |B p| ≠ max |C p| |D p|) : ContinuousAt ρ p := by
  let H : Y → ℝ → ℝ := fun y s => coshMeanDifference (A y) (B y) (C y) (D y) s
  have hcoeff : ∀ᶠ y in 𝓝 p, max |A y| |B y| ≠ max |C y| |D y| :=
    ((hA.abs.max hB.abs).continuousAt.ne_iff_eventually_ne
      (hC.abs.max hD.abs).continuousAt).mp hspread
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let δ := min (ε / 2) (ρ p / 2)
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (hρ p) (by norm_num))
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδρ : δ ≤ ρ p / 2 := min_le_right _ _
  let l := ρ p - δ
  let u := ρ p + δ
  have hl : 0 < l := by dsimp [l]; linarith [hρ p]
  have hls : l < ρ p := by dsimp [l]; linarith
  have hsu : ρ p < u := by dsimp [u]; linarith
  have hlu : l < u := hls.trans hsu
  have hHcont (s : ℝ) : Continuous (fun y => H y s) := by
    dsimp [H, coshMeanDifference]
    fun_prop
  have hHscont (y : Y) : Continuous (H y) := by
    dsimp [H, coshMeanDifference]
    fun_prop
  have hrange : ∀ᶠ y in 𝓝 p, ρ y ∈ Icc l u := by
    rcases coshMeanDifference_opposite_signs (A p) (B p) (C p) (D p) (ρ p) l u
        (hρ p) hl hls hsu (hroot p) hspread with hsign | hsign
    · have hL : ∀ᶠ y in 𝓝 p, 0 < H y l :=
        (isOpen_lt continuous_const (hHcont l)).mem_nhds hsign.1
      have hU : ∀ᶠ y in 𝓝 p, H y u < 0 :=
        (isOpen_lt (hHcont u) continuous_const).mem_nhds hsign.2
      filter_upwards [hcoeff, hL, hU] with y hy hLy hUy
      obtain ⟨w, hw, hHw⟩ := intermediate_value_Icc' hlu.le (hHscont y).continuousOn
        ⟨hUy.le, hLy.le⟩
      have he : ρ y = w := coshMeanDifference_positive_root_unique _ _ _ _ _ _
        (hρ y) (hl.trans_le hw.1) hy (hroot y) hHw
      exact he.symm ▸ hw
    · have hL : ∀ᶠ y in 𝓝 p, H y l < 0 :=
        (isOpen_lt (hHcont l) continuous_const).mem_nhds hsign.1
      have hU : ∀ᶠ y in 𝓝 p, 0 < H y u :=
        (isOpen_lt continuous_const (hHcont u)).mem_nhds hsign.2
      filter_upwards [hcoeff, hL, hU] with y hy hLy hUy
      obtain ⟨w, hw, hHw⟩ := intermediate_value_Icc hlu.le (hHscont y).continuousOn
        ⟨hLy.le, hUy.le⟩
      have he : ρ y = w := coshMeanDifference_positive_root_unique _ _ _ _ _ _
        (hρ y) (hl.trans_le hw.1) hy (hroot y) hHw
      exact he.symm ▸ hw
  filter_upwards [hrange] with y hy
  rw [Real.dist_eq, abs_lt]
  change ρ p - δ ≤ ρ y ∧ ρ y ≤ ρ p + δ at hy
  constructor <;> linarith [hy.1, hy.2]

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
