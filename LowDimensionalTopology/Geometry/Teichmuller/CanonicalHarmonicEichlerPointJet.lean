module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerPrimitive
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPassiveKernelCurves
public import LowDimensionalTopology.Geometry.Quasiconformal.SchwarzianIdentityVariation
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! # The actual normalized harmonic point variation in Eichler form -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Complex Metric
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces QuadraticBergman LiZhongQC TakhtajanTeo
open Quasiconformal.SchwarzianVariation
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

theorem sourceVarPhi_reflection
    {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hμ : IsBeltramiCoeff μ upperHalf k) :
    varPhi μ = conj ∘ varF μ ∘ conj := by
  funext z
  change varPhi μ z = conj (varF μ (conj z))
  rw [(eq_1_22_of_bounded hk hμ z).2, (eq_1_22_of_bounded hk hμ (conj z)).1]
  simp only [map_mul, map_neg, map_div₀, map_one, Complex.conj_ofReal]
  rw [← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with ζ
  simp only [kernelRU, map_mul, map_div₀, map_sub, map_one,
    Complex.conj_conj]

theorem sourceVarF_reflection
    {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hμ : IsBeltramiCoeff μ upperHalf k) :
    varF μ = conj ∘ varPhi μ ∘ conj := by
  funext z
  have h := congrArg conj (congrFun (sourceVarPhi_reflection hk hμ) (conj z))
  simpa only [Function.comp_def, Complex.conj_conj] using h.symm

/-- The existing actual active-axis variation is exactly the source `varF`,
including the original coefficient's zero value on the real axis. -/
theorem canonicalBiparameterFamily_active_source_derivative
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z : ℂ) :
    HasDerivAt (fun s : ℂ => canonicalBiparameterFamily R p q s 0 z)
      (varF (harmonicPlane R p q) z) 0 := by
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  have he : (fun w : ℂ => if w.im < 0 then 0 else harmonicPlane R p q w) =
      upperHalf.indicator (harmonicPlane R p q) := by
    funext w
    by_cases hw : 0 < w.im
    · simp [upperHalf, not_lt.mpr hw.le, hw]
    · by_cases hw' : w.im < 0
      · simp [upperHalf, hw, hw']
      · have him : w.im = 0 := le_antisymm (not_lt.mp hw) (not_lt.mp hw')
        simp [upperHalf, harmonicPlane, him]
  have h := actual_point_parameter_variation R p hp q z
  rw [he, ← vf_varF_eq_ahVar hk hμ] at h
  exact h

/-- Finite lower spatial derivatives of the same actual asymmetric family
have the corresponding derivatives of its actual variation as parameter jets. -/
theorem canonicalBiparameterFamily_active_lower_source_jet
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (n : ℕ)
    {w : ℂ} (hw : w ∈ lowerHalf) :
    HasDerivAt (fun s : ℂ => iteratedDeriv n (canonicalBiparameterFamily R p q s 0) w)
      (iteratedDeriv n (varF (harmonicPlane R p q)) w) 0 := by
  obtain ⟨ε, hε, hdata⟩ := asymmetric_lower_jets R p hp q
  obtain ⟨ha, hb, hc⟩ := hdata 0 (by norm_num)
  simp only [iteratedDeriv_zero] at ha hb hc
  exact hasDerivAt_iteratedDeriv_at_zero (mem_ball_self hε) isOpen_lowerHalf
    ha hb hc (fun z _hz => canonicalBiparameterFamily_active_source_derivative R p hp q z)
    n hw

/-- Differentiating the already proved actual Ahlfors-Weill rational formula
gives the source Ahlfors variation on the original compact surface. -/
theorem harmonicPlane_sourceVarF_ahlfors
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {z : ℂ} (hz : z ∈ upperHalf) :
    varF (harmonicPlane R p q) z =
      (z - conj z) ^ 2 / 2 * conj (deriv (deriv (varPhi (harmonicPlane R p q))) z) +
        (z - conj z) * conj (deriv (varPhi (harmonicPlane R p q)) z) +
        conj (varPhi (harmonicPlane R p q) z) := by
  let μ := harmonicPlane R p q
  let A := fun s : ℂ => canonicalBiparameterFamily R p q s 0
  have hw : conj z ∈ lowerHalf := by
    change (conj z).im < 0
    simpa only [Complex.conj_im] using neg_lt_zero.mpr hz
  have h0 : A 0 = id := by
    simpa only [A, map_zero] using
      (canonicalBiparameterFamily_diagonal R p q 0).trans (canonicalFamily_zero R p q)
  have h1 := canonicalBiparameterFamily_active_lower_source_jet R p hp q 1 hw
  have h2 := canonicalBiparameterFamily_active_lower_source_jet R p hp q 2 hw
  simp only [iteratedDeriv_succ', iteratedDeriv_zero] at h1 h2
  have e1 : deriv (A 0) (conj z) = 1 := by rw [h0, deriv_id]
  have e2 : deriv (deriv (A 0)) (conj z) = 0 := by rw [h0, deriv_id', deriv_const]
  have hden : 2 * deriv (A 0) (conj z) -
      (z - conj z) * deriv (deriv (A 0)) (conj z) ≠ 0 := by
    rw [e1, e2]
    norm_num
  have hquot := ((h1.pow 2).const_mul (2 * (z - conj z))).div
    ((h1.const_mul 2).sub (h2.const_mul (z - conj z))) hden
  have hsum := (canonicalBiparameterFamily_active_source_derivative R p hp q (conj z)).add hquot
  have hsum' : HasDerivAt
      (fun s : ℂ => A s (conj z) + 2 * (z - conj z) * deriv (A s) (conj z) ^ 2 /
        (2 * deriv (A s) (conj z) -
          (z - conj z) * deriv (deriv (A s)) (conj z)))
      (varF μ (conj z) + (z - conj z) * deriv (varF μ) (conj z) +
        (z - conj z) ^ 2 / 2 * deriv (deriv (varF μ)) (conj z)) 0 := by
    convert hsum using 1
    simp only [Pi.sub_apply, Pi.pow_apply]
    rw [e1, e2]
    dsimp only [μ]
    ring
  obtain ⟨ε, hε, hAW⟩ := canonicalBiparameterFamily_asymmetric_ahlforsWeill R p hp q
  have heq : (fun s : ℂ => A s z) =ᶠ[𝓝 0]
      fun s => A s (conj z) + 2 * (z - conj z) * deriv (A s) (conj z) ^ 2 /
        (2 * deriv (A s) (conj z) -
          (z - conj z) * deriv (deriv (A s)) (conj z)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hε] with s hs
    exact ((hAW s (mem_ball_zero_iff.mp hs)).2.2 z hz).2
  have hvar := (canonicalBiparameterFamily_active_source_derivative R p hp q z).unique
    (hsum'.congr_of_eventuallyEq heq)
  obtain ⟨k, hk, hμ⟩ := harmonicPlane_beltrami_bound R p hp q
  have hreflect := sourceVarF_reflection hk hμ
  change varF μ z = _
  change varF μ z = _ at hvar
  have e0 : varF μ (conj z) = conj (varPhi μ z) := by
    rw [hreflect]
    simp only [Function.comp_def, Complex.conj_conj, μ]
  have eD1 : deriv (varF μ) (conj z) = conj (deriv (varPhi μ) z) := by
    rw [hreflect, deriv_conj_conj]
    simp only [Function.comp_def, Complex.conj_conj, μ]
  have eD2 : deriv (deriv (varF μ)) (conj z) =
      conj (deriv (deriv (varPhi μ)) z) := by
    rw [hreflect, deriv_conj_conj, deriv_conj_conj]
    simp only [Function.comp_def, Complex.conj_conj, μ]
  rw [e0, eD1, eD2] at hvar
  dsimp only [μ] at hvar ⊢
  exact hvar.trans (by ring)

/-- The actual real Fréchet derivative has exactly the original Eichler point jet. -/
theorem canonicalFamily_eichlerPointJet
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z : ℍ) :
    HasFDerivAt (fun t : ℂ => canonicalFamily R p q t z)
      (eichlerPointJet (canonicalEichlerPrimitive R p q) z) 0 := by
  have h := canonicalFamily_sourceFirstDerivative R p hp q (z : ℂ)
  have hψ : canonicalEichlerPrimitive R p q =
      fun w : ℂ => (-2 : ℂ) * varPhi (harmonicPlane R p q) w := rfl
  convert h using 1
  ext a
  simp only [eichlerPointJet, hψ, deriv_const_mul_field',
    sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    map_mul, map_neg, map_ofNat]
  rw [harmonicPlane_sourceVarF_ahlfors R p hp q z.im_pos, Complex.sub_conj]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
