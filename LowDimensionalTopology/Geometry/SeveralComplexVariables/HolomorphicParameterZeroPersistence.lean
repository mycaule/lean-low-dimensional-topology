/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wu Xiaobin, the gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith

/-!
# Persistence of a zero in a holomorphic parameter family

The reciprocal maximum-modulus argument adapts the proof of
`RMT.hurwitz_injOn` in Wu Xiaobin's `LiZhongQC/RiemannMapping.lean`,
upstream commit `1c0d5473c020b66ed5106331a38a61536760b9b2`, Apache-2.0.
Compactness supplies uniform boundary control for nearby parameters.
No root factorization or preparation theorem is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.SeveralComplexVariables

/-- A smaller value at the center than every boundary value forces a zero
inside a holomorphic disc. -/
theorem exists_zero_of_norm_center_lt_boundary
    {f : ℂ → ℂ} {b : ℂ} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (closedBall b r))
    (hboundary : ∀ z ∈ sphere b r, ε ≤ ‖f z‖)
    (hcenter : ‖f b‖ < ε) :
    ∃ z ∈ ball b r, f z = 0 := by
  classical
  by_contra hnone
  have hne : ∀ z ∈ closedBall b r, f z ≠ 0 := by
    intro z hz hzero
    by_cases hzi : z ∈ ball b r
    · exact hnone ⟨z, hzi, hzero⟩
    · have hzs : z ∈ sphere b r := by
        apply mem_sphere.mpr
        exact le_antisymm (mem_closedBall.mp hz) (not_lt.mp (by
          simpa only [mem_ball] using hzi))
      have hbound := hboundary z hzs
      rw [hzero, norm_zero] at hbound
      exact hε.not_ge hbound
  have hdiff : DifferentiableOn ℂ (fun z => (f z)⁻¹) (closedBall b r) := hf.inv hne
  have hdc : DiffContOnCl ℂ (fun z => (f z)⁻¹) (ball b r) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball b hr.ne']
  have hbound : ∀ z ∈ frontier (ball b r), ‖(f z)⁻¹‖ ≤ ε⁻¹ := by
    intro z hz
    rw [frontier_ball b hr.ne'] at hz
    rw [norm_inv]
    exact inv_anti₀ hε (hboundary z hz)
  have hbcl : b ∈ closure (ball b r) := by
    rw [closure_ball b hr.ne']
    exact mem_closedBall_self hr.le
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hbound hbcl
  have hfb : 0 < ‖f b‖ := norm_pos_iff.mpr (hne b (mem_closedBall_self hr.le))
  rw [norm_inv, inv_le_inv₀ hfb hε] at hmax
  exact hcenter.not_ge hmax

/-- A zero of one slice, isolated from the boundary of a fixed closed disc,
persists in nearby slices within the same original open domain. -/
theorem holomorphic_parameter_zero_persistence
    {U : Set ((Fin 1 → ℂ) × ℂ)} (hU : IsOpen U)
    {f : ((Fin 1 → ℂ) × ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {a : Fin 1 → ℂ} {b : ℂ} {r : ℝ} (hr : 0 < r)
    (hdisc : ∀ z ∈ closedBall b r, (a, z) ∈ U)
    (hzero : f (a, b) = 0)
    (hboundary : ∀ z ∈ sphere b r, f (a, z) ≠ 0) :
    ∀ᶠ w in 𝓝 a, ∃ z ∈ ball b r, (w, z) ∈ U ∧ f (w, z) = 0 := by
  have hsphere : (sphere b r).Nonempty := by
    refine ⟨b + (r : ℂ), ?_⟩
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hc : ContinuousOn (fun z : ℂ => ‖f (a, z)‖) (sphere b r) :=
    (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => hdisc z (sphere_subset_closedBall hz))).norm
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere b r).exists_isMinOn hsphere hc
  let ε : ℝ := ‖f (a, z₀)‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr (hboundary z₀ hz₀))
  have hstrict : ∀ z ∈ sphere b r, ε < ‖f (a, z)‖ := by
    intro z hz
    exact (half_lt_self (norm_pos_iff.mpr (hboundary z₀ hz₀))).trans_le (hmin hz)
  have hnearDomain : ∀ᶠ w in 𝓝 a, ∀ z ∈ closedBall b r, (w, z) ∈ U :=
    (isCompact_closedBall b r).eventually_forall_of_forall_eventually
      (fun z hz => hU.mem_nhds (hdisc z hz))
  have hnearBoundary : ∀ᶠ w in 𝓝 a, ∀ z ∈ sphere b r, ε < ‖f (w, z)‖ := by
    apply (isCompact_sphere b r).eventually_forall_of_forall_eventually
    intro z hz
    exact Filter.Tendsto.eventually_const_lt (hstrict z hz)
      (hf (a, z) (hdisc z (sphere_subset_closedBall hz))).continuousAt.norm
  have hparameter : ContinuousAt (fun w : Fin 1 → ℂ => (w, b)) a :=
    continuousAt_id.prodMk continuousAt_const
  have hcenterContinuous : ContinuousAt (fun w : Fin 1 → ℂ => ‖f (w, b)‖) a :=
    ((hf (a, b) (hdisc b (mem_closedBall_self hr.le))).continuousAt.comp
      (f := fun w : Fin 1 → ℂ => (w, b)) (x := a) hparameter).norm
  have hnearCenter : ∀ᶠ w in 𝓝 a, ‖f (w, b)‖ < ε :=
    Filter.Tendsto.eventually_lt_const (by simpa only [hzero, norm_zero] using hε)
      hcenterContinuous
  filter_upwards [hnearDomain, hnearBoundary, hnearCenter] with w hwU hwB hwC
  have hslice : DifferentiableOn ℂ (fun z : ℂ => f (w, z)) (closedBall b r) := by
    intro z hz
    exact ((hf (w, z) (hwU z hz)).comp
      (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
  obtain ⟨z, hz, hzero⟩ := exists_zero_of_norm_center_lt_boundary hr hε hslice
    (fun z hz => (hwB z hz).le) hwC
  exact ⟨z, hz, hwU z (ball_subset_closedBall hz), hzero⟩

end LowDimensionalTopology.Geometry.SeveralComplexVariables
