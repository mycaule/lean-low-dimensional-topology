/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermBoundedCauchy
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermRegularDirection
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyRatio

/-! A bounded quotient of analytic functions has an actual analytic extension. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter Complex
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

/-- Riemann extension for a bounded quotient, using one regular complex line
and the actual analytic Cauchy integral family. -/
theorem exists_analytic_quotient_of_eventually_bounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {z : E} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hgne : ¬ ∀ᶠ y in 𝓝 z, g y = 0)
    {C : ℝ} (hbound : ∀ᶠ y in 𝓝 z, g y ≠ 0 → ‖f y / g y‖ ≤ C) :
    ∃ q : E → ℂ, AnalyticAt ℂ q z ∧
      ∀ᶠ y in 𝓝 z, g y ≠ 0 → q y = f y / g y := by
  obtain ⟨ρ, hρ, hball⟩ := eventually_nhds_iff_ball.mp
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and hbound))
  obtain ⟨v, s, hs, hcircle⟩ := exists_regular_direction_circle hg hgne
  let A : E × ℂ → E := fun x => z + x.1 + x.2 • v
  let F : E × ℂ → ℂ := f ∘ A
  let G : E × ℂ → ℂ := g ∘ A
  have hA : AnalyticAt ℂ A 0 := by
    exact (analyticAt_const.add analyticAt_fst).add (analyticAt_snd.smul analyticAt_const)
  have hAz : A 0 = z := by simp only [A, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero]
  have hF : AnalyticAt ℂ F 0 := hf.comp_of_eq hA hAz
  have hG : AnalyticAt ℂ G 0 := hg.comp_of_eq hA hAz
  obtain ⟨r, hr, hfamily⟩ := AnalyticFamily.analytic_circle_ratio hF hG
  have hδ : 0 < (ρ / 4) / (‖v‖ + 1) := by positivity
  obtain ⟨R, hR, hRsmall⟩ := exists_between (lt_min hs (lt_min hr hδ))
  have hRs := (lt_min_iff.mp hRsmall).1
  have hRr := (lt_min_iff.mp (lt_min_iff.mp hRsmall).2).1
  have hRδ := (lt_min_iff.mp (lt_min_iff.mp hRsmall).2).2
  have hRv : R * ‖v‖ < ρ / 4 := by
    have h := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp hRδ
    nlinarith
  have hpoint (y : E) (hy : ‖y‖ < ρ / 2) (w : ℂ) (hw : ‖w‖ ≤ R) :
      A (y, w) ∈ ball z ρ := by
    rw [mem_ball, dist_eq_norm]
    have he : A (y, w) - z = y + w • v := by dsimp only [A]; abel
    rw [he]
    have hnorm := norm_add_le y (w • v)
    rw [norm_smul] at hnorm
    have hmul := mul_le_mul_of_nonneg_right hw (norm_nonneg v)
    linarith
  have hGS : ∀ w ∈ sphere (0 : ℂ) R, G (0, w) ≠ 0 := by
    intro w hw
    simpa only [G, Function.comp_apply, A, zero_add, add_zero] using hcircle R hR hRs w hw
  have hnearS : ∀ᶠ y in 𝓝 (0 : E), ∀ w ∈ sphere (0 : ℂ) R, G (y, w) ≠ 0 := by
    apply (isCompact_sphere (0 : ℂ) R).eventually_forall_of_forall_eventually
    intro w hw
    have hpt := hpoint 0 (by simpa only [norm_zero] using half_pos hρ) w
      (by simpa only [mem_sphere, dist_zero_right] using (mem_sphere.mp hw).le)
    have hA' : AnalyticAt ℂ A (0, w) := by
      exact (analyticAt_const.add analyticAt_fst).add (analyticAt_snd.smul analyticAt_const)
    have hG' : AnalyticAt ℂ G (0, w) :=
      AnalyticAt.comp (f := A) (hball _ hpt).2.1 hA'
    exact hG'.continuousAt.eventually_ne (hGS w hw)
  let k : ℂ := (2 * Real.pi * Complex.I)⁻¹
  let H : E → ℂ := fun y => k • ∮ w in C(0, R), w⁻¹ • (F (y, w) / G (y, w))
  have hH : AnalyticAt ℂ H 0 := (hfamily R hR hRr hGS).const_smul (c := k)
  let q : E → ℂ := fun y => H (y - z)
  have hq : AnalyticAt ℂ q z :=
    hH.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self z)
  have ht : Tendsto (fun y : E => y - z) (𝓝 z) (𝓝 0) := by
    have hct : Continuous (fun y : E => y - z) := by fun_prop
    simpa only [sub_self] using hct.tendsto z
  refine ⟨q, hq, ?_⟩
  filter_upwards [ball_mem_nhds z (half_pos hρ), ht.eventually hnearS] with y hy hyS hgy
  have hy0 : ‖y - z‖ < ρ / 2 := by simpa only [mem_ball, dist_eq_norm] using hy
  have ha (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) R) :
      AnalyticAt ℂ (fun t => F (y - z, t)) w := by
    have hpt := hpoint (y - z) hy0 w (by simpa only [mem_closedBall, dist_zero_right] using hw)
    have harg : AnalyticAt ℂ (fun t : ℂ => A (y - z, t)) w := by dsimp only [A]; fun_prop
    exact AnalyticAt.comp (f := fun t : ℂ => A (y - z, t)) (hball _ hpt).1 harg
  have hb (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) R) :
      AnalyticAt ℂ (fun t => G (y - z, t)) w := by
    have hpt := hpoint (y - z) hy0 w (by simpa only [mem_closedBall, dist_zero_right] using hw)
    have harg : AnalyticAt ℂ (fun t : ℂ => A (y - z, t)) w := by dsimp only [A]; fun_prop
    exact AnalyticAt.comp (f := fun t : ℂ => A (y - z, t)) (hball _ hpt).2.1 harg
  have hb0 : G (y - z, 0) ≠ 0 := by
    simpa only [G, Function.comp_apply, A, zero_smul, add_zero, add_sub_cancel] using hgy
  have hCb (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) R) (hgw : G (y - z, w) ≠ 0) :
      ‖F (y - z, w) / G (y - z, w)‖ ≤ C :=
    (hball _ (hpoint (y - z) hy0 w (by simpa only [mem_closedBall, dist_zero_right] using hw))).2.2 hgw
  have heq := circleIntegral_quotient_eq_of_bounded hR ha hb hyS hb0 hCb
  change k • (∮ w in C(0, R), w⁻¹ • (F (y - z, w) / G (y - z, w))) = _
  rw [heq]
  have hk : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, ofReal_eq_zero, OfNat.ofNat_ne_zero,
      Real.pi_ne_zero, I_ne_zero, or_self, not_false_eq_true]
  rw [inv_smul_smul₀ hk]
  simp only [F, G, Function.comp_apply, A, zero_smul, add_zero, add_sub_cancel]

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
