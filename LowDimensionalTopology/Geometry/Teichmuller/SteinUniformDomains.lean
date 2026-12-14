/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SteinInverseBall

/-! Holomorphic convexity for bounded finite-dimensional domains with uniformly bounded centered charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.SteinDomain
open LiZhongQC Filter Metric
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U K : Set E} {a : E}


def HasCenter (U : Set E) (a : E) : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
    (F : E → Y) (G : Y → E), AnalyticOnNhd ℂ F U ∧
      (∀ z ∈ U, ‖F z‖ ≤ 3/2) ∧ F a = 0 ∧ DifferentiableOn ℂ G (ball 0 (1/2)) ∧
      (∀ y ∈ ball 0 (1/2), G y ∈ U ∧ F (G y) = y) ∧ (∀ z ∈ U, G (F z) = z)

variable [FiniteDimensional ℂ E]

theorem closure_subset_of_tests (hu : IsOpen U)
    (hcent : ∀ x ∈ U, HasCenter U x) {B : ℝ} (hb : 0 < B) (hB : ∀ z ∈ U, ‖z‖ ≤ B)
    (hk : IsCompact K) (hku : K ⊆ U) {S : Set E} (hsu : S ⊆ U)
    (hs : ∀ z ∈ S, InHull U K z) : closure S ⊆ U := by
  obtain ⟨δ, hd, hδ⟩ := hk.exists_thickening_subset_open hu hku
  have hball (z : E) (hz : z ∈ K) : ball z δ ⊆ U :=
    fun _ hw => hδ (mem_thickening_iff.mpr ⟨z, hz, hw⟩)
  let r := min (1/8 : ℝ) (δ / 6 / (32 * B))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have hrd : 32 * B * r ≤ δ / 6 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 32 * B)).mp (min_le_right _ _)
  intro x hx
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hx (δ / 6 * r) (by positivity)
  obtain ⟨Y, _, _, F, G, hf, hbf, hfa, hg, hi, hj⟩ := hcent z (hsu hz)
  exact thickness hu (hsu hz) (hs z hz) hd hb hball hB hr hr' hrd hf hbf hfa hg hi hj hdist

theorem compact_of_tests {M : Type*} [TopologicalSpace M] {e : M → E}
    (he : IsOpenEmbedding e) (hcent : ∀ x ∈ range e, HasCenter (range e) x)
    {B : ℝ} (hb : 0 < B) (hB : ∀ z ∈ range e, ‖z‖ ≤ B)
    {K S : Set M} (hk : IsCompact K) (hc : IsClosed S)
    (hs : ∀ x ∈ S, InHull (range e) (e '' K) (e x)) : IsCompact S := by
  have hsub := closure_subset_of_tests he.isOpen_range hcent hb hB (hk.image he.continuous)
    (image_subset_range _ _) (image_subset_range e S) (by rintro _ ⟨x, hx, rfl⟩; exact hs x hx)
  have heq : closure (e '' S) = e '' S := by
    refine Subset.antisymm ?_ subset_closure
    intro z hz
    obtain ⟨x, rfl⟩ := hsub hz
    refine ⟨x, ?_, rfl⟩
    rw [← hc.closure_eq, he.isEmbedding.isInducing.closure_eq_preimage_closure_image]
    exact hz
  rw [he.isEmbedding.isCompact_iff]
  refine (isCompact_closedBall (0 : E) B).of_isClosed_subset (closure_eq_iff_isClosed.mp heq) ?_
  exact fun x hx => mem_closedBall_zero_iff.mpr (hB x (image_subset_range e S hx))

end LowDimensionalTopology.Geometry.Teichmuller.SteinDomain
