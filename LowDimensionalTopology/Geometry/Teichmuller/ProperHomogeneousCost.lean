/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SublinearPeriodCost
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Continuous positive homogeneous functions vanishing only at zero are proper in finite dimension. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Teichmuller


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isProperMap_of_positive_homogeneous (f : E → ℝ) (hf : Continuous f)
    (hp : ∀ x : E, x ≠ 0 → 0 < f x)
    (hs : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r * f x) : IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, fun K hK => ?_⟩
  rcases subsingleton_or_nontrivial E with h | h
  · exact (Set.finite_univ.subset (subset_univ _)).isCompact
  obtain ⟨z, hz, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hf.continuousOn
  have hpos : 0 < f z := hp z (by
    intro he
    simp only [Metric.mem_sphere, he, dist_self, zero_ne_one] at hz)
  obtain ⟨C, hC⟩ := hK.bddAbove
  apply (isCompact_closedBall (0 : E) (max 0 C / f z)).of_isClosed_subset
    (hK.isClosed.preimage hf)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hpos]
  by_cases he : x = 0
  · rw [he, norm_zero, zero_mul]
    exact le_max_left _ _
  have hnx := norm_pos_iff.mpr he
  have hb : f z ≤ f (‖x‖⁻¹ • x) := hm (show ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne'])
  rw [hs _ (inv_pos.mpr hnx).le, inv_mul_eq_div, le_div_iff₀ hnx, mul_comm] at hb
  exact hb.trans ((hC hx).trans (le_max_right _ _))

end LowDimensionalTopology.Geometry.Teichmuller
