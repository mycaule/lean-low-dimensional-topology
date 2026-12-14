module

public import LowDimensionalTopology.Geometry.Quasiconformal.ConformalCauchyTailBounds

/-!
# An integrable majorant for the actual conformal commutator derivative

Local continuity of the input supplies a bound on one compact upper ball.
Outside that ball the two given ordinary first-order integrands supply the
majorant, with their original anchor normalization kept inside the integral.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Metric Filter MeasureTheory Topology

namespace LowDimensionalTopology.Geometry.Quasiconformal

open LiZhongQC

/-- The two original first-order integrability assumptions and local
continuity give an actual uniform L1 derivative majorant near any upper
evaluation point. -/
theorem conformalCauchyCommutator_derivative_majorant
    (e : ℂ ≃ₜ ℂ) (he : DifferentiableOn ℂ e upperHalf)
    (h : ℂ → ℂ) (hh : ContinuousOn h upperHalf) {a x : ℂ}
    (ha : a ∈ lowerHalf) (hx : x ∈ upperHalf)
    (hPull : IntegrableOn (fun y : ℂ => h y * deriv e y / (e y - e x)) upperHalf)
    (hOrd : Integrable (fun y : ℂ => h y * (1 / (y - x) - 1 / (y - a))) volume) :
    ∃ δ : ℝ, 0 < δ ∧ ball x δ ⊆ upperHalf ∧ ∃ B : ℂ → ℝ,
      Integrable B (volume.restrict upperHalf) ∧
        ∀ v ∈ ball x δ, ∀ y ∈ upperHalf,
          ‖h y * deriv (fun z : ℂ => conformalCauchyDifference e z y) v‖ ≤ B y := by
  classical
  obtain ⟨r₀, hr₀, hr₀Upper, C, hC, hCb⟩ :=
    conformalCauchyDifference_local_derivative_bound e he hx
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hclosed : closedBall x r ⊆ upperHalf := by
    intro y hy
    apply hr₀Upper
    apply mem_ball.mpr
    have hy' := mem_closedBall.mp hy
    dsimp only [r] at hy'
    linarith
  obtain ⟨H₀, hH₀⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hh.mono hclosed)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    ((he.deriv isOpen_upperHalf).continuousOn.mono hclosed)
  let H : ℝ := max H₀ 0
  let M : ℝ := max M₀ 0
  have hH : 0 ≤ H := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨ε, hε, hsep⟩ := conformalCauchy_homeomorph_separation e x hr
  obtain ⟨η, hη, hηb⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt e x from e.continuous.continuousAt) (ε / 2) (half_pos hε)
  let δ : ℝ := min (r / 2) η
  have hδ : 0 < δ := lt_min (half_pos hr) hη
  have hδr : δ ≤ r / 2 := min_le_left _ _
  have hδη : δ ≤ η := min_le_right _ _
  have hδclosed : ball x δ ⊆ closedBall x r := by
    intro v hv
    apply mem_closedBall.mpr
    have hv' := mem_ball.mp hv
    linarith
  have hδUpper : ball x δ ⊆ upperHalf := hδclosed.trans hclosed
  have hxa : x ≠ a := by
    intro hxa
    have hx' : 0 < x.im := hx
    have ha' : a.im < 0 := ha
    have hxa' := congrArg Complex.im hxa
    linarith
  let Cp : ℝ := 4 * M / ε
  let Co : ℝ := 4 / ‖x - a‖ * (1 + ‖x - a‖ / r)
  let B : ℂ → ℝ := fun y => (ball x r).indicator (fun _ : ℂ => C * H) y +
    Cp * ‖h y * deriv e y / (e y - e x)‖ +
      Co * ‖h y * (1 / (y - x) - 1 / (y - a))‖
  have hCp : 0 ≤ Cp := by dsimp only [Cp]; positivity
  have hCo : 0 ≤ Co := by dsimp only [Co]; positivity
  have hconst : IntegrableOn (fun _ : ℂ => C * H) (ball x r) (volume : Measure ℂ) :=
    integrableOn_const measure_ball_lt_top.ne
  have hBi : Integrable B (volume.restrict upperHalf) :=
    ((hconst.integrable_indicator measurableSet_ball).integrableOn.add
      (hPull.norm.const_mul Cp)).add (hOrd.integrableOn.norm.const_mul Co)
  refine ⟨δ, hδ, hδUpper, B, hBi, ?_⟩
  intro v hv y hy
  have hv' : ‖v - x‖ ≤ r / 2 := by
    have hv'' : ‖v - x‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hv
    exact (hv''.trans_le hδr).le
  have hvImage : ‖e v - e x‖ ≤ ε / 2 := by
    have hvη : dist v x < η := (mem_ball.mp hv).trans_le hδη
    have hdist := hηb hvη
    exact (show ‖e v - e x‖ < ε / 2 from by simpa only [dist_eq_norm] using hdist).le
  have hDv : ‖deriv e v‖ ≤ M := (hM₀ v (hδclosed hv)).trans (le_max_left _ _)
  by_cases hyr : y ∈ ball x r
  · have hyR : y ∈ ball x r₀ := by
      apply mem_ball.mpr
      have hy' := mem_ball.mp hyr
      dsimp only [r] at hy'
      linarith
    have hvR : v ∈ ball x r₀ := by
      apply mem_ball.mpr
      have hv'' := mem_ball.mp hv
      dsimp only [r] at hδr
      linarith
    have hhy : ‖h y‖ ≤ H := (hH₀ y (ball_subset_closedBall hyr)).trans (le_max_left _ _)
    have hlocal : ‖h y * deriv (fun z : ℂ => conformalCauchyDifference e z y) v‖ ≤ C * H := by
      rw [norm_mul]
      exact (mul_le_mul hhy (hCb v hvR y hyR) (norm_nonneg _) hH).trans_eq (mul_comm H C)
    dsimp only [B]
    rw [indicator_of_mem hyr]
    have hp0 : 0 ≤ Cp * ‖h y * deriv e y / (e y - e x)‖ := mul_nonneg hCp (norm_nonneg _)
    have ho0 : 0 ≤ Co * ‖h y * (1 / (y - x) - 1 / (y - a))‖ :=
      mul_nonneg hCo (norm_nonneg _)
    linarith
  · have hyr' : r ≤ ‖y - x‖ := by
      have hn : ¬dist y x < r := fun hlt => hyr (mem_ball.mpr hlt)
      simpa only [dist_eq_norm] using le_of_not_gt hn
    have hne : v ≠ y := by
      intro h
      subst v
      linarith
    have hya : y ≠ a := by
      intro hya
      have hy' : 0 < y.im := hy
      have ha' : a.im < 0 := ha
      have hya' := congrArg Complex.im hya
      linarith
    have hd := conformalCauchyDifference_hasDerivAt_of_ne he e.injective.injOn
      (hδUpper hv) hy hne
    have hvalue : h y *
        (deriv e v * deriv e y / (e v - e y) ^ 2 - 1 / (v - y) ^ 2) =
      h y * deriv e v * deriv e y / (e v - e y) ^ 2 - h y / (y - v) ^ 2 := by
      rw [sub_sq_comm v y]
      ring
    rw [hd.deriv, hvalue]
    have hp := conformalCauchy_pulled_tail_bound hε hM (hsep y hyr') hvImage hDv
      (h := h y)
    have ho := conformalCauchy_ordinary_tail_bound hr hyr' hv' hxa hya (h := h y)
    calc
      _ ≤ ‖h y * deriv e v * deriv e y / (e v - e y) ^ 2‖ + ‖h y / (y - v) ^ 2‖ :=
        norm_sub_le _ _
      _ ≤ Cp * ‖h y * deriv e y / (e y - e x)‖ +
          Co * ‖h y * (1 / (y - x) - 1 / (y - a))‖ := add_le_add hp ho
      _ = B y := by simp only [B, indicator_of_notMem hyr, zero_add]

end LowDimensionalTopology.Geometry.Quasiconformal
