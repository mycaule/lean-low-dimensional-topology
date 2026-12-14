module

public import LowDimensionalTopology.External.LiZhongQC.Ch07.S25_QuadraticDifferentials
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Two actual natural-coordinate arcs at a regular joining point

Each side is parametrized in its own natural coordinate by its signed real
displacement divided by its positive absolute displacement. The two charts
of the same coefficient differ locally by sign and translation. If the
induced signs disagreed across the joining point, opposite parameter values
would have the same image. The supplied embedding excludes this. One common
affine formula and the analytic local inverse then give regular smoothness
at the join, with quadratic velocity exactly one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

private theorem horizontal_rate_sign {d : ℝ} (hd : d ≠ 0) :
    d / |d| = 1 ∨ d / |d| = -1 := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · right
    rw [abs_of_neg hn, div_neg, div_self hd]
  · left
    rw [abs_of_pos hp, div_self hd]

/-- Two embedded actual natural-coordinate arcs, each timed by its positive
real displacement, have the same nonzero affine formula in the first chart
near their regular join. Their actual piecewise function is smooth there and
has normalized quadratic velocity one. -/
theorem horizontal_natural_arcs_regular_join
    {ψ : ℂ → ℂ} {z₀ : ℂ}
    (eL eR : OpenPartialHomeomorph ℂ ℂ)
    (hzL : z₀ ∈ eL.source) (hzR : z₀ ∈ eR.source)
    (haL : AnalyticOnNhd ℂ (eL : ℂ → ℂ) eL.source)
    (haR : AnalyticOnNhd ℂ (eR : ℂ → ℂ) eR.source)
    (hdL : ∀ z ∈ eL.source, deriv (eL : ℂ → ℂ) z ^ 2 = ψ z)
    (hdR : ∀ z ∈ eR.source, deriv (eR : ℂ → ℂ) z ^ 2 = ψ z)
    (hreg : ψ z₀ ≠ 0)
    (dL dR : ℝ) (hneL : dL ≠ 0) (hneR : dR ≠ 0)
    (α β : ℝ → ℂ) (hα : ContinuousAt α 0) (hβ : ContinuousAt β 0)
    (hα0 : α 0 = z₀) (hβ0 : β 0 = z₀)
    (hclockL : ∀ᶠ u : ℝ in 𝓝 0,
      eL (α u) = eL z₀ + ((dL / |dL| : ℝ) : ℂ) * (u : ℂ))
    (hclockR : ∀ᶠ u : ℝ in 𝓝 0,
      eR (β u) = eR z₀ + ((dR / |dR| : ℝ) : ℂ) * (u : ℂ))
    (r : ℝ) (hr : 0 < r)
    (hinj : InjOn (fun u : ℝ => if u ≤ 0 then α u else β u) (Ioo (-r) r)) :
    let c : ℝ → ℂ := fun u => if u ≤ 0 then α u else β u
    ∃ v : ℝ, (v = 1 ∨ v = -1) ∧
      (∀ᶠ u : ℝ in 𝓝 0, eL (c u) = eL z₀ + (v : ℂ) * (u : ℂ)) ∧
      ContDiffAt ℝ ∞ c 0 ∧ deriv c 0 ≠ 0 ∧ ψ (c 0) * deriv c 0 ^ 2 = 1 := by
  classical
  let c : ℝ → ℂ := fun u => if u ≤ 0 then α u else β u
  let vL : ℝ := dL / |dL|
  let vR : ℝ := dR / |dR|
  have hvL : vL = 1 ∨ vL = -1 := horizontal_rate_sign hneL
  have hvR : vR = 1 ∨ vR = -1 := horizontal_rate_sign hneR
  have hαT : Tendsto α (𝓝 0) (𝓝 z₀) := by simpa only [hα0] using hα.tendsto
  have hβT : Tendsto β (𝓝 0) (𝓝 z₀) := by simpa only [hβ0] using hβ.tendsto
  have hsqL : ∀ᶠ z in 𝓝 z₀,
      deriv (fun w => eL w - eL z₀) z ^ 2 = ψ z := by
    filter_upwards [eL.open_source.mem_nhds hzL] with z hz
    simpa only [deriv_sub_const] using hdL z hz
  have hsqR : ∀ᶠ z in 𝓝 z₀,
      deriv (fun w => eR w - eR z₀) z ^ 2 = ψ z := by
    filter_upwards [eR.open_source.mem_nhds hzR] with z hz
    simpa only [deriv_sub_const] using hdR z hz
  have hunique := eq25_3_natural_parameter_unique
    ((haL z₀ hzL).sub analyticAt_const) ((haR z₀ hzR).sub analyticAt_const)
    (sub_self _) (sub_self _) hsqL hsqR hreg
  have htransition : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ z in 𝓝 z₀, eL z - eL z₀ = (ε : ℂ) * (eR z - eR z₀) := by
    rcases hunique with h | h
    · exact ⟨1, Or.inl rfl, by
        simpa only [Pi.sub_apply, Complex.ofReal_one, one_mul] using h⟩
    · exact ⟨-1, Or.inr rfl, by
        simpa only [Pi.sub_apply, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using h⟩
  obtain ⟨ε, hε, htransition⟩ := htransition
  let w : ℝ := ε * vR
  have hw : w = 1 ∨ w = -1 := by
    rcases hε with he | he <;> rcases hvR with hv | hv <;> simp [w, he, hv]
  have hright : ∀ᶠ u : ℝ in 𝓝 0,
      eL (β u) = eL z₀ + (w : ℂ) * (u : ℂ) := by
    filter_upwards [hβT.eventually htransition, hclockR] with u ht hu
    rw [hu, add_sub_cancel_left] at ht
    calc
      eL (β u) = eL z₀ + (ε : ℂ) * ((vR : ℂ) * (u : ℂ)) :=
        (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
      _ = eL z₀ + (w : ℂ) * (u : ℂ) := by
        dsimp only [w]
        rw [Complex.ofReal_mul]
        ring
  have hsame : w = vL := by
    have hsign : w = vL ∨ w = -vL := by
      rcases hvL with hv | hv <;> rcases hw with hw' | hw' <;> simp [hv, hw']
    rcases hsign with hsame | hopp
    · exact hsame
    · exfalso
      have hN := (hclockL.and (hαT.eventually (eL.open_source.mem_nhds hzL))).and
        (hright.and (hβT.eventually (eL.open_source.mem_nhds hzL)))
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hN
      let u : ℝ := min r δ / 2
      have hu : 0 < u := half_pos (lt_min hr hδ)
      have hur : u < r := (half_lt_self (lt_min hr hδ)).trans_le (min_le_left _ _)
      have huδ : u < δ := (half_lt_self (lt_min hr hδ)).trans_le (min_le_right _ _)
      have hminus := hδsub (show -u ∈ ball (0 : ℝ) δ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hu]
        exact huδ)
      have hplus := hδsub (show u ∈ ball (0 : ℝ) δ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu]
        exact huδ)
      have hcoord : eL (α (-u)) = eL (β u) := by
        rw [hminus.1.1, hplus.2.1, hopp]
        dsimp only [vL]
        push_cast
        ring
      have heq : c (-u) = c u := by
        dsimp only [c]
        rw [ite_eq_left (neg_nonpos.mpr hu.le), ite_eq_right (not_le_of_gt hu)]
        exact eL.injOn hminus.1.2 hplus.2.2 hcoord
      have htime : -u = u := hinj
        (by constructor <;> linarith only [hu, hur])
        (by constructor <;> linarith only [hu, hur]) heq
      linarith only [hu, htime]
  have hcommon : ∀ᶠ u : ℝ in 𝓝 0,
      eL (c u) = eL z₀ + (vL : ℂ) * (u : ℂ) := by
    filter_upwards [hclockL, hright] with u huL huR
    dsimp only [c]
    split_ifs
    · exact huL
    · simpa only [hsame] using huR
  have hc0 : c 0 = z₀ := by
    change (if (0 : ℝ) ≤ 0 then α 0 else β 0) = z₀
    rw [ite_eq_left le_rfl, hα0]
  have hcT : Tendsto c (𝓝 0) (𝓝 z₀) := hαT.if' hβT
  have hD : deriv (eL : ℂ → ℂ) z₀ ≠ 0 := by
    intro hzero
    apply hreg
    rw [← hdL z₀ hzL, hzero, zero_pow (by decide)]
  let H := (haL z₀ hzL).hasStrictDerivAt
  let χ : ℂ → ℂ := H.localInverse (eL : ℂ → ℂ) (deriv (eL : ℂ → ℂ) z₀) z₀ hD
  have hχa : AnalyticAt ℂ χ (eL z₀) := (haL z₀ hzL).analyticAt_localInverse hD
  let K : ℝ → ℂ := fun u => eL z₀ + (vL : ℂ) * (u : ℂ)
  have hK0 : K 0 = eL z₀ := by simp only [K, Complex.ofReal_zero, mul_zero, add_zero]
  have hKsm : ContDiff ℝ ∞ K := by
    dsimp only [K]
    exact contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hχr : ContDiffAt ℝ ∞ χ (K 0) := by
    rw [hK0]
    exact (hχa.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hcEq : c =ᶠ[𝓝 (0 : ℝ)] χ ∘ K := by
    filter_upwards [hcommon, hcT.eventually (H.eventually_left_inverse hD)] with u hu hi
    change c u = χ (eL z₀ + (vL : ℂ) * (u : ℂ))
    rw [← hu]
    exact hi.symm
  have hsm : ContDiffAt ℝ ∞ c 0 :=
    (hχr.comp 0 hKsm.contDiffAt).congr_of_eventuallyEq hcEq
  have hKder : HasDerivAt K (vL : ℂ) 0 := by
    simpa only [K, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (vL : ℂ)).const_add (eL z₀)
  have hχder : HasDerivAt χ (deriv (eL : ℂ → ℂ) z₀)⁻¹ (K 0) := by
    rw [hK0]
    exact (H.to_localInverse hD).hasDerivAt
  have hcder : HasDerivAt c ((deriv (eL : ℂ → ℂ) z₀)⁻¹ * (vL : ℂ)) 0 :=
    (hχder.comp 0 hKder).congr_of_eventuallyEq hcEq
  have hvne : (vL : ℂ) ≠ 0 := by
    rcases hvL with h | h <;> simp [h]
  have hvsq : (vL : ℂ) ^ 2 = 1 := by
    rcases hvL with h | h <;> simp [h]
  refine ⟨vL, hvL, hcommon, hsm, ?_, ?_⟩
  · rw [hcder.deriv]
    exact mul_ne_zero (inv_ne_zero hD) hvne
  · change ψ (c 0) * deriv c 0 ^ 2 = 1
    rw [hc0, hcder.deriv, ← hdL z₀ hzL]
    calc
      deriv (eL : ℂ → ℂ) z₀ ^ 2 *
          ((deriv (eL : ℂ → ℂ) z₀)⁻¹ * (vL : ℂ)) ^ 2 =
          (deriv (eL : ℂ → ℂ) z₀ * (deriv (eL : ℂ → ℂ) z₀)⁻¹) ^ 2 * (vL : ℂ) ^ 2 := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hD, one_pow, one_mul, hvsq]

end LowDimensionalTopology.Geometry.Teichmuller
