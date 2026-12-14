/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalFiniteness
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLiftedFiniteMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticProjectionDistance

/-! Continuity and splitting of the original quadratic distance. The estimates
also apply when the chosen endpoint or the crossing point is singular. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {q : S → ℂ → ℂ}

/-- The full extended distance is jointly continuous, including pairs
of points that need not lie in any one flat chart. -/
theorem continuous_quadratic_distance [IsManifold 𝓘(ℂ) ω S] (hq : IsHolQuadDiff q) :
    Continuous (fun x : S × S => phiDistRS q x.1 x.2) := by
  have hz (a : S) : Tendsto (fun z : S × S => phiDistRS q z.1 z.2) (𝓝 (a, a)) (𝓝 0) := by
    obtain ⟨W, hW, hc, _⟩ := s25s_distance_local_control hq a
    rw [← local_quadratic_distance_self hq a]
    exact hc.continuousAt (prod_mem_nhds hW hW)
  refine continuous_iff_continuousAt.mpr fun z => tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    have h₁ : Tendsto (fun y : S × S => phiDistRS q z.1 y.1) (𝓝 z) (𝓝 0) :=
      (hz _).comp (tendsto_const_nhds.prodMk_nhds continuousAt_fst)
    have h₂ : Tendsto (fun y : S × S => phiDistRS q y.2 z.2) (𝓝 z) (𝓝 0) :=
      (hz _).comp (continuousAt_snd.prodMk_nhds tendsto_const_nhds)
    have h := (h₁.add (tendsto_const_nhds (x := b))).add h₂
    filter_upwards [h.eventually (gt_mem_nhds (show 0 + b + 0 < phiDistRS q z.1 z.2 by
      simpa only [zero_add, add_zero] using hb))] with y hy
    by_contra! hbad
    exact hy.not_ge ((s25s_dist_triangle z.1 y.2 z.2).trans
      (add_le_add_left ((s25s_dist_triangle z.1 y.1 y.2).trans (by gcongr)) _))
  · intro b hb
    have h₁ : Tendsto (fun y : S × S => phiDistRS q y.1 z.1) (𝓝 z) (𝓝 0) :=
      (hz _).comp (continuousAt_fst.prodMk_nhds tendsto_const_nhds)
    have h₂ : Tendsto (fun y : S × S => phiDistRS q z.2 y.2) (𝓝 z) (𝓝 0) :=
      (hz _).comp (tendsto_const_nhds.prodMk_nhds continuousAt_snd)
    have h := (h₁.add (tendsto_const_nhds (x := phiDistRS q z.1 z.2))).add h₂
    filter_upwards [h.eventually (gt_mem_nhds (show 0 + phiDistRS q z.1 z.2 + 0 < b by
      simpa only [zero_add, add_zero] using hb))] with y hy
    exact ((s25s_dist_triangle y.1 z.2 y.2).trans
      (add_le_add_left (s25s_dist_triangle y.1 z.1 z.2) _)).trans_lt hy

/-- A minimum crosses the hyperbolic unit sphere without losing length. -/
theorem quadratic_minimum_split
    {Q : ℍ → ℂ → ℂ} {a b : ℍ} (hab : 1 < dist a b)
    (γ : Path a b) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    (∀ η : Path a b, phiLengthPath Q γ ≤ phiLengthPath Q η) →
    ∃ c : ℍ, dist a c = 1 ∧ phiDistRS Q a c + phiDistRS Q c b ≤ phiDistRS Q a b := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  intro hmin
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (continuous_const.dist γ.continuous_extend).continuousOn
    (show (1 : ℝ) ∈ Icc (dist a (γ.extend 0)) (dist a (γ.extend 1)) by
      rw [γ.extend_zero, γ.extend_one, dist_self]; exact ⟨zero_le_one, hab.le⟩)
  have ht0 : 0 < t := ht.1.lt_of_ne (by
    intro h; subst t; simp only [γ.extend_zero, dist_self, zero_ne_one] at he)
  have ht1 : t < 1 := ht.2.lt_of_ne (by
    intro h; subst t; simp only [γ.extend_one] at he; exact hab.ne he.symm)
  obtain ⟨σ, _, hσ⟩ := s25i_subpath_length (q := Q) γ le_rfl ht0 ht.2
  obtain ⟨τ, _, hτ⟩ := s25i_subpath_length (q := Q) γ ht.1 ht1 le_rfl
  have h := (add_le_add ((s25s_dist_le_length σ).trans hσ) ((s25s_dist_le_length τ).trans hτ)).trans
    (s25i_split_ge γ ht.1 ht.2)
  rw [γ.extend_zero, γ.extend_one] at h
  exact ⟨_, he, h.trans (le_iInf hmin)⟩

end LowDimensionalTopology.Geometry.Teichmuller
