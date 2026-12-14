/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-! # An open real-valued map cannot have constant boundary values on a compact region

Extrema on the actual compact closure occur on the actual frontier. Openness
excludes a constant interior image. This supplies a topological obstruction
for a normalized invariant coordinate on a cyclic surface quotient.
-/

@[expose] public section
set_option autoImplicit false
open Set Topology Metric

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

variable {Y : Type*} [TopologicalSpace Y] {U : Set Y} {f : Y → ℝ}

private theorem openMap_isMaxOn_not_mem (hU : IsOpen U) (hf : IsOpenMap f)
    {x : Y} (hx : IsMaxOn f (closure U) x) : x ∉ U := by
  intro hxU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hf U hU).mem_nhds (mem_image_of_mem f hxU))
  have hm : f x + r / 2 ∈ ball (f x) r := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith
  obtain ⟨y, hy, he⟩ := hball hm
  have hb : f y ≤ f x := hx (subset_closure hy)
  rw [he] at hb
  linarith

private theorem openMap_isMinOn_not_mem (hU : IsOpen U) (hf : IsOpenMap f)
    {x : Y} (hx : IsMinOn f (closure U) x) : x ∉ U := by
  intro hxU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hf U hU).mem_nhds (mem_image_of_mem f hxU))
  have hm : f x - r / 2 ∈ ball (f x) r := by
    rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
    linarith
  obtain ⟨y, hy, he⟩ := hball hm
  have hb : f x ≤ f y := hx (subset_closure hy)
  rw [he] at hb
  linarith

/-- A continuous open real-valued function has nonconstant actual frontier
values on every nonempty open region with compact closure. -/
theorem openMap_not_constant_on_frontier (hU : IsOpen U) (hne : U.Nonempty)
    (hcompact : IsCompact (closure U)) (hc : Continuous f) (ho : IsOpenMap f)
    (c : ℝ) : ¬ ∀ x ∈ frontier U, f x = c := by
  intro hboundary
  obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn (hne.mono subset_closure) hc.continuousOn
  obtain ⟨b, hb, hmax⟩ := hcompact.exists_isMaxOn (hne.mono subset_closure) hc.continuousOn
  have haF : a ∈ frontier U := by
    rw [hU.frontier_eq]
    exact ⟨ha, openMap_isMinOn_not_mem hU ho hmin⟩
  have hbF : b ∈ frontier U := by
    rw [hU.frontier_eq]
    exact ⟨hb, openMap_isMaxOn_not_mem hU ho hmax⟩
  obtain ⟨x, hx⟩ := hne
  have hval : f x = c := le_antisymm
    ((hmax (subset_closure hx)).trans_eq (hboundary b hbF))
    ((hboundary a haF).symm.trans_le (hmin (subset_closure hx)))
  have hxmax : IsMaxOn f (closure U) x := by
    intro y hy
    rw [hval]
    exact (hmax hy).trans_eq (hboundary b hbF)
  exact openMap_isMaxOn_not_mem hU ho hxmax hx

end LowDimensionalTopology.Geometry.Auxiliary.Topology
