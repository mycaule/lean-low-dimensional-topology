module

public import LowDimensionalTopology.Geometry.Quasiconformal.ConformalCauchyKernelCancellation

/-!
# Local bounds for the diagonal-filled conformal Cauchy difference

The ordinary one-variable Cauchy estimate bounds its derivative uniformly
when both points approach the same upper point. Global injectivity supplies
the separation on the surrounding circle.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Metric Filter MeasureTheory Topology

namespace LowDimensionalTopology.Geometry.Quasiconformal

open LiZhongQC

/-- A plane homeomorphism uniformly separates the image of a fixed point
from the images of points outside any fixed ball about it. -/
theorem conformalCauchy_homeomorph_separation (e : ℂ ≃ₜ ℂ) (x : ℂ)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℂ, r ≤ ‖y - x‖ → ε ≤ ‖e y - e x‖ := by
  have hopen : IsOpen (e '' ball x r) := e.isOpenMap _ isOpen_ball
  have hmem : e x ∈ e '' ball x r := ⟨x, mem_ball_self hr, rfl⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  refine ⟨ε, hε, ?_⟩
  intro y hy
  by_contra h
  have hey : e y ∈ ball (e x) ε := mem_ball.mpr (by
    simpa only [dist_eq_norm] using lt_of_not_ge h)
  obtain ⟨z, hz, hzy⟩ := hsub hey
  have hzy' : z = y := e.injective hzy
  subst z
  have hyl : ‖y - x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
  linarith

/-- The filled conformal Cauchy difference has one uniform derivative
bound when its two upper points range in a sufficiently small common ball. -/
theorem conformalCauchyDifference_local_derivative_bound (e : ℂ ≃ₜ ℂ)
    (he : DifferentiableOn ℂ e upperHalf) {x : ℂ} (hx : x ∈ upperHalf) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ upperHalf ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ v ∈ ball x r, ∀ y ∈ ball x r,
        ‖deriv (fun z : ℂ => conformalCauchyDifference e z y) v‖ ≤ C := by
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (isOpen_upperHalf.mem_nhds hx)
  let R : ℝ := ρ / 8
  have hR : 0 < R := by dsimp only [R]; positivity
  have hclosed : closedBall x (4 * R) ⊆ upperHalf := by
    intro z hz
    apply hρsub
    have hz' : dist z x ≤ 4 * R := mem_closedBall.mp hz
    apply mem_ball.mpr
    dsimp only [R] at hz'
    linarith
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x (4 * R)).exists_bound_of_continuousOn
    ((he.deriv isOpen_upperHalf).continuousOn.mono hclosed)
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMb (y : ℂ) (hy : y ∈ closedBall x (4 * R)) : ‖deriv e y‖ ≤ M :=
    (hM₀ y hy).trans (le_max_left _ _)
  obtain ⟨ε, hε, hsep⟩ := conformalCauchy_homeomorph_separation e x hR
  obtain ⟨δ, hδ, hδbound⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt e x from e.continuous.continuousAt)
    (ε / 2) (half_pos hε)
  let r : ℝ := min (R / 4) δ
  have hr : 0 < r := lt_min (by positivity) hδ
  have hrR : r ≤ R / 4 := min_le_left _ _
  have hrδ : r ≤ δ := min_le_right _ _
  have hball : ball x r ⊆ upperHalf := by
    intro v hv
    apply hclosed
    apply mem_closedBall.mpr
    have hv' := mem_ball.mp hv
    linarith
  let C₀ : ℝ := (M / (ε / 2) + 1 / R) / (2 * R)
  refine ⟨r, hr, hball, max C₀ 0, le_max_right _ _, ?_⟩
  intro v hv y hy
  have hv' : ‖v - x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hv
  have hy' : ‖y - x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hy
  have hey : ‖e y - e x‖ < ε / 2 := by
    have hyδ : dist y x < δ := by simpa only [dist_eq_norm] using hy'.trans_le hrδ
    simpa only [dist_eq_norm] using hδbound hyδ
  have hlocal : closedBall v (2 * R) ⊆ upperHalf := by
    intro z hz
    apply hclosed
    apply mem_closedBall.mpr
    have hz' : ‖z - v‖ ≤ 2 * R := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have ht := norm_sub_le_norm_sub_add_norm_sub z v x
    rw [dist_eq_norm]
    linarith
  have hdiff := conformalCauchyDifference_differentiableOn he
    (e.injective.injOn : InjOn e upperHalf) (hball hy)
  have hCauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (show 0 < 2 * R by positivity) (hdiff.diffContOnCl_ball hlocal) (C := M / (ε / 2) + 1 / R)
  apply (hCauchy ?_).trans (le_max_left _ _)
  intro z hz
  have hz' : ‖z - v‖ = 2 * R := by simpa only [mem_sphere, dist_eq_norm] using hz
  have hzFar : R ≤ ‖z - x‖ := by
    have ht := norm_sub_le_norm_sub_add_norm_sub z x v
    rw [norm_sub_rev x v] at ht
    linarith
  have hzy : R ≤ ‖z - y‖ := by
    have ht₁ := norm_sub_le_norm_sub_add_norm_sub z y v
    have ht₂ := norm_sub_le_norm_sub_add_norm_sub y x v
    rw [norm_sub_rev x v] at ht₂
    linarith
  have hFzy : ε / 2 ≤ ‖e z - e y‖ := by
    have hεz := hsep z hzFar
    have ht := norm_sub_le_norm_sub_add_norm_sub (e z) (e y) (e x)
    linarith
  have hne : z ≠ y := by
    intro h
    rw [h, sub_self, norm_zero] at hzy
    linarith
  rw [conformalCauchyDifference_of_ne hne (fun h => hne (e.injective h))]
  calc
    _ ≤ ‖deriv e y / (e y - e z)‖ + ‖1 / (y - z)‖ := norm_sub_le _ _
    _ = ‖deriv e y‖ / ‖e z - e y‖ + 1 / ‖z - y‖ := by
      rw [norm_div, norm_div, norm_one, norm_sub_rev (e y) (e z), norm_sub_rev y z]
    _ ≤ M / (ε / 2) + 1 / R := by
      apply add_le_add
      · apply div_le_div₀ hM ?_ (half_pos hε) hFzy
        apply hMb
        apply mem_closedBall.mpr
        rw [dist_eq_norm]
        linarith
      · exact one_div_le_one_div_of_le hR hzy

end LowDimensionalTopology.Geometry.Quasiconformal
