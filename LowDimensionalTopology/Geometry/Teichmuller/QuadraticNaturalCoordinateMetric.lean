module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticConeDistanceThreshold
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.UniformizedUniqueness

/-! Actual path lengths and distances in a supplied natural coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A single actual Lipschitz chart computes the original subinterval length. -/
theorem phiLengthOn_eq_chart_integral [IsManifold 𝓘(ℂ) ω S]
    {q : S → ℂ → ℂ} (hq : IsHolQuadDiff q) {a b : S} (γ : Path a b)
    (p : S) {s t : ℝ} (hst : s ≤ t)
    (hsrc : ∀ u ∈ Icc s t, γ.extend u ∈ (chartAt ℂ p).source)
    (hLip : ∃ K : NNReal,
      LipschitzOnWith K (fun u : ℝ => chartAt ℂ p (γ.extend u)) (Icc s t)) :
    phiLengthOn q γ s t = ∫⁻ u in Ioo s t,
      phiDensity (q p) (chartAt ℂ p (γ.extend u)) *
        ‖deriv (fun v : ℝ => chartAt ℂ p (γ.extend v)) u‖ₑ := by
  let D : ℝ → ℝ≥0∞ := fun u => phiDensity (q p) (chartAt ℂ p (γ.extend u)) *
    ‖deriv (fun v : ℝ => chartAt ℂ p (γ.extend v)) u‖ₑ
  apply le_antisymm
  · unfold phiLengthOn
    refine iInf_le_of_le 1 (iInf_le_of_le ![s, t]
      (iInf_le_of_le (fun _ => p) (iInf_le_of_le ?_ ?_)))
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · rw [Fin.monotone_iff_le_succ]
        intro i
        fin_cases i
        exact hst
      · intro i
        fin_cases i
        exact ⟨by rintro _ ⟨u, hu, rfl⟩; exact hsrc u hu, hLip⟩
    · norm_num
  · unfold phiLengthOn
    refine le_iInf fun n => le_iInf fun τ => le_iInf fun x => le_iInf fun h => ?_
    have hsum : (∑ i : Fin n, ∫⁻ u in Ioo (τ i.castSucc) (τ i.succ), D u) =
        ∫⁻ u in Ioo s t, D u := by
      rw [utm_a_lintegral_sum_eq D n τ h.2.2.1, h.1, h.2.1]
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    apply le_of_eq
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have huI : u ∈ Icc s t := by
      constructor
      · have hsτ : s ≤ τ i.castSucc := by
          rw [← h.1]
          exact h.2.2.1 (Fin.zero_le _)
        exact hsτ.trans hu.1.le
      · have hτt : τ i.succ ≤ t := by
          rw [← h.2.1]
          exact h.2.2.1 (Fin.le_last _)
        exact hu.2.le.trans hτt
    exact (s26n_density_speed_chart hq (x i) p γ.continuous_extend.continuousAt
      ((h.2.2.2 i).1 ⟨u, Ioo_subset_Icc_self hu, rfl⟩) (hsrc u huI)).symm

/-- The supplied normalized coordinate computes the original path length,
including intervals containing the coordinate's zero. -/
theorem phiLengthOn_eq_naturalCoordinate_integral [IsManifold 𝓘(ℂ) ω S]
    {q : S → ℂ → ℂ} (hq : IsHolQuadDiff q) (p : S) (m : ℕ)
    (ζ : ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (han : ∀ z ∈ closedBall (chartAt ℂ p p) r,
      AnalyticAt ℂ ζ z ∧ deriv ζ z ≠ 0 ∧
        q p z = (((m : ℂ) + 2) / 2) ^ 2 * ζ z ^ m * deriv ζ z ^ 2)
    (hinj : InjOn ζ (closedBall (chartAt ℂ p p) r))
    {a b : S} (γ : Path a b) {s t : ℝ} (hst : s ≤ t)
    (hsrc : ∀ u ∈ Icc s t, γ.extend u ∈ (chartAt ℂ p).source)
    (hball : ∀ u ∈ Icc s t, chartAt ℂ p (γ.extend u) ∈ ball (chartAt ℂ p p) r)
    (hLip : ∃ K : NNReal,
      LipschitzOnWith K (fun u : ℝ => chartAt ℂ p (γ.extend u)) (Icc s t)) :
    phiLengthOn q γ s t = ∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)
        (ζ (chartAt ℂ p (γ.extend u))) *
          ‖deriv (fun v : ℝ => ζ (chartAt ℂ p (γ.extend v))) u‖ₑ := by
  rw [phiLengthOn_eq_chart_integral hq γ p hst hsrc hLip]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  exact s25e_pw hq p m ζ hr han hinj γ.continuous_extend.continuousAt
    (hsrc u (Ioo_subset_Icc_self hu)) (hball u (Ioo_subset_Icc_self hu))

/-- On a sufficiently small genuine neighborhood, the original surface
distance is exactly the complete normalized cone distance. -/
theorem exists_phiDistRS_eq_naturalCoordinate [T2Space S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ) ω S] {q : S → ℂ → ℂ} (hq : IsHolQuadDiff q) (hne : q ≠ 0)
    (p : S) (m : ℕ) (ζ : ℂ → ℂ)
    (hζ : AnalyticAt ℂ ζ (chartAt ℂ p p)) (hζ0 : ζ (chartAt ℂ p p) = 0)
    (hζd : deriv ζ (chartAt ℂ p p) ≠ 0)
    (hζq : ∀ᶠ z in 𝓝 (chartAt ℂ p p),
      q p z = (((m : ℂ) + 2) / 2) ^ 2 * ζ z ^ m * deriv ζ z ^ 2) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      phiDistRS q a b = metricDist univ
        (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
          (ζ (chartAt ℂ p a)) (ζ (chartAt ℂ p b)) := by
  obtain ⟨W, hW, hlower⟩ := s25e_surface_lower hq hne p m ζ hζ hζ0 hζd hζq
  obtain ⟨U, hU, hUW, hupper⟩ := s25e_surface_upper hq hne p m ζ hζ hζ0 hζd hζq W hW
  refine ⟨U, hU, fun a ha b hb => le_antisymm ?_ ?_⟩
  · obtain ⟨γ, _, hγ⟩ := hupper a ha b hb
    exact (s25s_dist_le_length γ).trans hγ
  · exact le_iInf fun γ => hlower a (hUW ha) b (hUW hb) γ

end LowDimensionalTopology.Geometry.Teichmuller
