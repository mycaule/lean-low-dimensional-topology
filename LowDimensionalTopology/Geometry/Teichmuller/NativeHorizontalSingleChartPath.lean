module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeSmoothArcPath
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Natural timing of one actual regular leaf arc in a single chart

The original embedded path stays in the supplied natural chart and has
constant imaginary coordinate. Its normalized real coordinate is an order
isomorphism of the unit interval. Reparametrizing by its inverse retains the
original path values and gives both endpoint forms of the affine natural
clock. Regularity is required on this whole closed arc, including its two
endpoints; the analytic inverse then gives one native smooth piece.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- Normalize only the clock of an actual embedded regular arc in one
natural chart. The returned order isomorphism recovers the exact original
path, and the two affine formulas directly supply the two-arc joining input.
The nonzero coefficient hypothesis concerns the entire supplied closed arc. -/
theorem native_horizontal_single_chart_path
    {ψ : ℂ → ℂ} {a b : UpperHalfPlane}
    (γ : Path a b) (hγi : Function.Injective γ)
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hsrc : ∀ u : unitInterval, (γ u : ℂ) ∈ e.source)
    (him : ∀ u : unitInterval, (e (γ u : ℂ)).im = (e (a : ℂ)).im)
    (ha : AnalyticOnNhd ℂ (e : ℂ → ℂ) e.source)
    (hd : ∀ z ∈ e.source, deriv (e : ℂ → ℂ) z ^ 2 = ψ z)
    (hreg : ∀ u : unitInterval, ψ (γ u : ℂ) ≠ 0) :
    let d : ℝ := (e (b : ℂ)).re - (e (a : ℂ)).re
    ∃ (δ : Path a b) (σ : unitInterval ≃o unitInterval)
      (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1),
      HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ ∧
      Function.Injective δ ∧ Set.range δ = Set.range γ ∧
      (∀ u : unitInterval, (δ u : ℂ) ∈ e.source) ∧ d ≠ 0 ∧
      (∀ u : unitInterval,
        e (δ u : ℂ) = e (a : ℂ) + (d : ℂ) * ((u : ℝ) : ℂ)) ∧
      (∀ u : unitInterval,
        e (δ u : ℂ) = e (b : ℂ) + (d : ℂ) * (((u : ℝ) - 1 : ℝ) : ℂ)) ∧
      γ = δ.reparam σ σ.continuous hσ0 hσ1 := by
  classical
  let d : ℝ := (e (b : ℂ)).re - (e (a : ℂ)).re
  let r : unitInterval → ℝ := fun u => (e (γ u : ℂ)).re
  have hrc : Continuous r := Complex.continuous_re.comp
    (e.continuousOn.comp_continuous
      (UpperHalfPlane.continuous_coe.comp γ.continuous) hsrc)
  have hri : Function.Injective r := by
    intro u v huv
    apply hγi
    apply UpperHalfPlane.coe_injective
    apply e.injOn (hsrc u) (hsrc v)
    exact Complex.ext huv ((him u).trans (him v).symm)
  have hdne : d ≠ 0 := by
    intro he
    have hr01 : r 0 = r 1 := by
      dsimp only [r]
      rw [γ.source, γ.target]
      dsimp only [d] at he
      linarith only [he]
    have h01 := hri hr01
    exact zero_ne_one h01
  let f : unitInterval → ℝ := fun u => (r u - (e (a : ℂ)).re) / d
  have hfc : Continuous f := (hrc.sub continuous_const).div_const d
  have hfi : Function.Injective f := by
    intro u v huv
    apply hri
    exact sub_left_inj.mp ((div_left_inj₀ hdne).mp huv)
  have hf0 : f 0 = 0 := by
    simp only [f, r, γ.source, sub_self, zero_div]
  have hf1 : f 1 = 1 := by
    change (r 1 - (e (a : ℂ)).re) / d = 1
    dsimp only [r]
    rw [γ.target]
    exact div_self hdne
  have hfm : StrictMono f :=
    hfc.strictMono_of_inj_boundedOrder (by
      change f 0 ≤ f 1
      rw [hf0, hf1]
      exact zero_le_one) hfi
  let s : unitInterval → unitInterval := fun u => ⟨f u,
    ⟨hf0 ▸ hfm.monotone u.property.1, hf1 ▸ hfm.monotone u.property.2⟩⟩
  have hsc : Continuous s := hfc.subtype_mk _
  have hs0 : s 0 = 0 := Subtype.ext hf0
  have hs1 : s 1 = 1 := Subtype.ext hf1
  have hsm : StrictMono s := fun _ _ huv => hfm huv
  have hss : Function.Surjective s := by
    intro u
    obtain ⟨v, _hv, hvu⟩ := intermediate_value_Icc
      (show (0 : unitInterval) ≤ 1 from zero_le_one) hsc.continuousOn
      (show u ∈ Icc (s 0) (s 1) by rw [hs0, hs1]; exact u.property)
    exact ⟨v, hvu⟩
  let σ : unitInterval ≃o unitInterval := StrictMono.orderIsoOfSurjective s hsm hss
  have hσ (u : unitInterval) : σ u = s u := by
    exact congrFun (StrictMono.coe_orderIsoOfSurjective s hsm hss) u
  have hσ0 : σ 0 = 0 := (hσ 0).trans hs0
  have hσ1 : σ 1 = 1 := (hσ 1).trans hs1
  have hinv0 : σ.symm 0 = 0 := by
    apply σ.injective
    rw [σ.apply_symm_apply, hσ0]
  have hinv1 : σ.symm 1 = 1 := by
    apply σ.injective
    rw [σ.apply_symm_apply, hσ1]
  let δ : Path a b := γ.reparam σ.symm σ.symm.continuous hinv0 hinv1
  have hδi : Function.Injective δ := hγi.comp σ.symm.injective
  have hδrange : Set.range δ = Set.range γ :=
    Path.range_reparam γ σ.symm.continuous hinv0 hinv1
  have hδsrc (u : unitInterval) : (δ u : ℂ) ∈ e.source := hsrc (σ.symm u)
  have hclock (u : unitInterval) :
      e (δ u : ℂ) = e (a : ℂ) + (d : ℂ) * ((u : ℝ) : ℂ) := by
    have hsu : s (σ.symm u) = u := (hσ _).symm.trans (σ.apply_symm_apply u)
    have hfu := congrArg (fun t : unitInterval => (t : ℝ)) hsu
    change (r (σ.symm u) - (e (a : ℂ)).re) / d = (u : ℝ) at hfu
    have hre := (div_eq_iff hdne).mp hfu
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      change r (σ.symm u) = (e (a : ℂ)).re + d * (u : ℝ)
      linarith only [hre]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero]
      exact him (σ.symm u)
  have hend : e (b : ℂ) = e (a : ℂ) + (d : ℂ) := by
    simpa only [δ.target, Set.Icc.coe_one, Complex.ofReal_one, mul_one] using hclock 1
  have hclock_end (u : unitInterval) :
      e (δ u : ℂ) = e (b : ℂ) + (d : ℂ) * (((u : ℝ) - 1 : ℝ) : ℂ) := by
    rw [hclock u, hend]
    push_cast
    ring
  let K : ℝ → ℂ := fun t => e (a : ℂ) + (d : ℂ) * (t : ℂ)
  let F : ℝ → ℂ := fun t => e.symm (K t)
  have hδF (u : unitInterval) : (δ u : ℂ) = F (u : ℝ) := by
    change (δ u : ℂ) = e.symm (e (a : ℂ) + (d : ℂ) * ((u : ℝ) : ℂ))
    rw [← hclock u, e.left_inv (hδsrc u)]
  have hKsm : ContDiff ℝ ∞ K :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hFsm : ContDiffOn ℝ ∞ F (Icc 0 1) := by
    intro t ht
    let u : unitInterval := ⟨t, ht⟩
    have hD : deriv (e : ℂ → ℂ) (δ u : ℂ) ≠ 0 := by
      intro hzero
      apply hreg (σ.symm u)
      change ψ (δ u : ℂ) = 0
      rw [← hd _ (hδsrc u), hzero, zero_pow (by decide)]
    have han := ha (δ u : ℂ) (hδsrc u)
    have hInv : AnalyticAt ℂ (e.symm : ℂ → ℂ) (e (δ u : ℂ)) :=
      e.analyticAt_symm' (hδsrc u) han
        (han.differentiableAt.hasDerivAt.hasFDerivAt_equiv hD).fderiv
    have hKt : K t = e (δ u : ℂ) := (hclock u).symm
    have hInvR : ContDiffAt ℝ ∞ (e.symm : ℂ → ℂ) (K t) := by
      rw [hKt]
      exact (hInv.restrictScalars (𝕜 := ℝ)).contDiffAt
    exact (hInvR.comp t hKsm.contDiffAt).contDiffWithinAt
  have hFi : InjOn F (Icc 0 1) := by
    intro s hs t ht he
    have hδeq : δ ⟨s, hs⟩ = δ ⟨t, ht⟩ := by
      apply UpperHalfPlane.coe_injective
      rw [hδF ⟨s, hs⟩, hδF ⟨t, ht⟩]
      exact he
    exact congrArg (fun u : unitInterval => (u : ℝ)) (hδi hδeq)
  have hF0 : F 0 = (a : ℂ) := by
    simpa only [Set.Icc.coe_zero, δ.source] using (hδF 0).symm
  have hF1 : F 1 = (b : ℂ) := by
    simpa only [Set.Icc.coe_one, δ.target] using (hδF 1).symm
  have hupper (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (F t).im := by
    rw [← hδF ⟨t, ht⟩]
    exact (δ ⟨t, ht⟩).im_pos
  obtain ⟨η, hηsm, _hηi, hηcoe⟩ :=
    exists_native_piecewiseSmooth_path_of_complex_arc hFsm hFi hF0 hF1 hupper
  have hηeq : η = δ := by
    apply Path.ext
    funext u
    exact UpperHalfPlane.coe_injective ((hηcoe u).trans (hδF u).symm)
  have hδsm : HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ := hηeq ▸ hηsm
  refine ⟨δ, σ, hσ0, hσ1, hδsm, hδi, hδrange, hδsrc, hdne, hclock, hclock_end, ?_⟩
  apply Path.ext
  funext u
  change γ u = γ (σ.symm (σ u))
  rw [σ.symm_apply_apply]

end LowDimensionalTopology.Geometry.Teichmuller
