module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedKernelOrder
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicDoubleCircleControl
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The jointly measurable three-term mixed kernel

The original radial limits are measurable through their ordinary truncated
integrals. This gives a joint almost-everywhere identity in both original
spatial variables, in the parameter order of the actual inner integral.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter MeasureTheory Topology Metric
open scoped ComplexConjugate UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces GammaMeasurableBeltrami LiZhongQC WeilPetersson

private theorem source_flatArea_sigmaFinite : SigmaFinite flatArea := by
  let : IsFiniteMeasureOnCompacts flatArea :=
    IsFiniteMeasureOnCompacts.comap' volume UpperHalfPlane.continuous_coe
      UpperHalfPlane.measurableEmbedding_coe
  infer_instance

private theorem upperIntegral_eq_flat (f : ℂ → ℂ) :
    (∫ w : ℂ in upperHalf, f w) = ∫ w : ℍ, f w ∂flatArea := by
  have h := UpperHalfPlane.measurableEmbedding_coe.integral_map
    (μ := flatArea) f
  rw [map_flat_coe] at h
  exact h

private theorem measurable_upperExtension_parameter
    {A : Type*} [MeasurableSpace A] {f : A → ℍ → ℂ}
    (hf : Measurable (fun v : A × ℍ => f v.1 v.2)) :
    Measurable (fun v : A × ℂ => SourceKernel.upperExtension (f v.1) v.2) := by
  classical
  let S : Set (A × ℂ) := {v | 0 < v.2.im}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (Complex.continuous_im.measurable.comp measurable_snd)
  have hz : Measurable (fun v : S => (⟨v.1.2, v.2⟩ : ℍ)) := by
    apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
    exact measurable_snd.comp measurable_subtype_coe
  have hm : Measurable (fun v : S => (v.1.1, (⟨v.1.2, v.2⟩ : ℍ))) :=
    (measurable_fst.comp measurable_subtype_coe).prodMk hz
  exact Measurable.dite (hf.comp hm) measurable_const hS

/-- A jointly measurable input with a genuine radial principal value at each
measurable evaluation point has a measurable Hilbert value. -/
theorem measurable_radial_hilbert_parameter
    {A : Type*} [MeasurableSpace A] {f : A → ℂ → ℂ} {x : A → ℂ}
    (hf : Measurable (fun v : A × ℂ => f v.1 v.2)) (hx : Measurable x)
    (hpv : ∀ a : A, SourceKernel.PrincipalValueExists (f a) (x a)) :
    Measurable (fun a : A => hilbertHSmooth (f a) (x a)) := by
  let T : ℝ → A → ℂ := fun r a => -(1 / Real.pi : ℂ) *
    ∫ w in {w : ℂ | r < ‖w - x a‖}, f a w / (w - x a) ^ 2
  have hTm (r : ℝ) : Measurable (T r) := by
    let I : A × ℂ → ℂ := {v : A × ℂ | r < ‖v.2 - x v.1‖}.indicator
      (fun v => f v.1 v.2 / (v.2 - x v.1) ^ 2)
    have hI : Measurable I :=
      (hf.div ((measurable_snd.sub (hx.comp measurable_fst)).pow_const 2)).indicator
        (measurableSet_lt measurable_const (measurable_snd.sub (hx.comp measurable_fst)).norm)
    have hInt :=
      (hI.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
    have heq : T r = fun a => -(1 / Real.pi : ℂ) * ∫ w : ℂ, I (a, w) := by
      funext a
      dsimp only [T]
      congr 1
      have hset : MeasurableSet {w : ℂ | r < ‖w - x a‖} :=
        measurableSet_lt measurable_const (measurable_id.sub_const (x a)).norm
      change (∫ w : ℂ in {w : ℂ | r < ‖w - x a‖}, f a w / (w - x a) ^ 2) =
        ∫ w : ℂ, {w : ℂ | r < ‖w - x a‖}.indicator
          (fun w => f a w / (w - x a) ^ 2) w
      exact (integral_indicator (f := fun w : ℂ => f a w / (w - x a) ^ 2)
        (μ := (volume : Measure ℂ)) hset).symm
    rw [heq]
    exact measurable_const.mul hInt
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ?_⟩
    intro n
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  apply measurable_of_tendsto_metrizable (fun n => hTm (r n))
  exact tendsto_pi_nhds.mpr (fun a => (hpv a).2.comp hr)

private theorem measurable_parameter_deriv_zero
    {A : Type*} [MeasurableSpace A] {F : ℂ → A → ℂ} {r : ℝ} (hr : 0 < r)
    (hm : ∀ s ∈ ball (0 : ℂ) r, Measurable (F s))
    (hd : ∀ a : A, DifferentiableAt ℂ (fun s => F s a) 0) :
    Measurable (fun a : A => deriv (fun s => F s a) 0) := by
  classical
  let Q : ℂ → A → ℂ := fun s a =>
    if s ∈ ball (0 : ℂ) r then (F s a - F 0 a) / s else 0
  have hQ (s : ℂ) : Measurable (Q s) := by
    by_cases hs : s ∈ ball (0 : ℂ) r
    · simpa only [Q, ite_eq_left hs] using
        ((hm s hs).fun_sub (hm 0 (mem_ball_self hr))).div_const s
    · simpa only [Q, ite_eq_right hs] using
        (measurable_const : Measurable (fun _ : A => (0 : ℂ)))
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℂ)) hQ
  apply tendsto_pi_nhds.mpr
  intro a
  have heq : (fun s => Q s a) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun s => (F s a - F 0 a) / s := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with s hs
    simp only [Q, ite_eq_left hs]
  apply (tendsto_congr' heq).2
  simpa only [zero_add, div_eq_mul_inv, smul_eq_mul, mul_comm] using
    (hd a).hasDerivAt.tendsto_slope_zero

private theorem measurable_reflected_input
    (μ : ℍ → ℂ) (H : ℍ → ℍ → ℂ) (hμ : Measurable μ)
    (hH : Measurable (fun v : ℍ × ℍ => H v.1 v.2)) :
    Measurable (fun v : ℍ × ℂ => SourceKernel.upperExtension
      (fun a : ℍ => μ a * conj (H a v.1)) v.2) := by
  exact measurable_upperExtension_parameter
    (f := fun z a : ℍ => μ a * conj (H a z))
    ((hμ.comp measurable_snd).fun_mul
      (Complex.continuous_conj.measurable.comp (hH.comp measurable_swap)))

private def mixedThreeTermsInput
    (μ : ℍ → ℂ) (H : ℍ → ℍ → ℂ) (x z : ℍ) : ℂ :=
  let a : ℂ := conj (z : ℂ)
  let k : ℂ := 1 / ((x : ℂ) - a) ^ 2
  let J := SourceKernel.upperExtension (fun η : ℍ => μ η * conj (H η z))
  let D := ∫ η : ℍ, μ η / ((η : ℂ) - a) ^ 2 *
    ∫ w : ℍ, conj (μ w) /
      ((conj (w : ℂ) - x) ^ 2 * (conj (w : ℂ) - η) ^ 2) ∂flatArea ∂flatArea
  k * D + (Real.pi : ℂ) ^ 2 * k * hilbertHSmooth J x +
    (-(Real.pi : ℂ) * H z x) * (-(Real.pi : ℂ) * conj (H x z))

private theorem mixedThreeTermsInput_measurable
    (μ ν : ℍ → ℂ) (H : ℍ → ℍ → ℂ)
    (hμ : Measurable μ) (hν : Measurable ν)
    (hH : Measurable (fun v : ℍ × ℍ => H v.1 v.2))
    (hpv : ∀ z x : ℍ, SourceKernel.PrincipalValueExists
      (SourceKernel.upperExtension (fun η : ℍ => μ η * conj (H η z))) x) :
    Measurable (fun v : ℍ × ℍ => (2 / (Real.pi : ℂ) ^ 2) *
      conj (ν v.2) * mixedThreeTermsInput μ H v.1 v.2) := by
  let : SigmaFinite flatArea := source_flatArea_sigmaFinite
  let P := fun v : ℍ × ℍ => H v.2 v.1
  have hP : Measurable P := hH.comp measurable_swap
  let J := fun z : ℍ => SourceKernel.upperExtension (fun η : ℍ => μ η * conj (H η z))
  have hJ : Measurable (fun v : ℍ × ℂ => J v.1 v.2) :=
    measurable_reflected_input μ H hμ hH
  have hO : Measurable (fun v : ℍ × ℍ => hilbertHSmooth (J v.2) v.1) :=
    measurable_radial_hilbert_parameter
      (f := fun (v : ℍ × ℍ) (y : ℂ) => J v.2 y)
      (x := fun v : ℍ × ℍ => (v.1 : ℂ))
      (hJ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (UpperHalfPlane.measurable_coe.comp measurable_fst) (fun v => hpv v.2 v.1)
  let C := fun v : (ℍ × ℍ) × ℍ => ∫ w : ℍ, conj (μ w) /
    ((conj (w : ℂ) - v.1.1) ^ 2 * (conj (w : ℂ) - v.2) ^ 2) ∂flatArea
  have hC : Measurable C := by
    have hm : Measurable (fun v : ((ℍ × ℍ) × ℍ) × ℍ => conj (μ v.2) /
        ((conj (v.2 : ℂ) - v.1.1.1) ^ 2 * (conj (v.2 : ℂ) - v.1.2) ^ 2)) := by
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  let D := fun v : ℍ × ℍ => ∫ η : ℍ,
    μ η / ((η : ℂ) - conj (v.2 : ℂ)) ^ 2 * C (v, η) ∂flatArea
  have hD : Measurable D := by
    have hm : Measurable (fun v : (ℍ × ℍ) × ℍ =>
        μ v.2 / ((v.2 : ℂ) - conj (v.1.2 : ℂ)) ^ 2 * C v) := by
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hk : Measurable (fun v : ℍ × ℍ => 1 / ((v.1 : ℂ) - conj (v.2 : ℂ)) ^ 2) := by
    fun_prop
  change Measurable (fun v : ℍ × ℍ => (2 / (Real.pi : ℂ) ^ 2) * conj (ν v.2) *
    ((1 / ((v.1 : ℂ) - conj (v.2 : ℂ)) ^ 2) * D v +
      (Real.pi : ℂ) ^ 2 * (1 / ((v.1 : ℂ) - conj (v.2 : ℂ)) ^ 2) *
        hilbertHSmooth (J v.2) v.1 +
      (-(Real.pi : ℂ) * P v) * (-(Real.pi : ℂ) * conj (P (v.2, v.1)))))
  fun_prop

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The three actual ordered terms of the mixed square-kernel integrand.
The cross term is ordinary. The two singular terms retain the original
positive radial limits; the inner reflected limit precedes the outer one. -/
def canonicalMixedKernelThreeTerms
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (x z : ℍ) : ℂ :=
  let a : ℂ := conj (z : ℂ)
  let k : ℂ := 1 / ((x : ℂ) - a) ^ 2
  let P := hilbertHSmooth (canonicalPassiveWeightedKernelInput R p q z 0) x
  let Q := fun η : ℍ => conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p q η 0) z)
  let J₂ := SourceKernel.upperExtension (fun η => harmonicPlane R p q η * Q η)
  let D := ∫ η : ℍ, harmonicPlane R p q η / ((η : ℂ) - a) ^ 2 *
    ∫ w : ℍ, conj (harmonicPlane R p q w) /
      ((conj (w : ℂ) - x) ^ 2 * (conj (w : ℂ) - η) ^ 2) ∂flatArea ∂flatArea
  let B₁ := k * D
  let B₂ := (Real.pi : ℂ) ^ 2 * k * hilbertHSmooth J₂ x
  let B₃ := (-(Real.pi : ℂ) * P) * (-(Real.pi : ℂ) * Q x)
  B₁ + B₂ + B₃

/-- The three ordered terms with their actual square-kernel variation factor. -/
def canonicalMixedKernelThreeTermIntegrand
    (q qtest : HolomorphicQuadraticDifferential R.toRiemannAtlas) (x z : ℍ) : ℂ :=
  (2 / (Real.pi : ℂ) ^ 2) * conj (harmonicPlane R p qtest z) *
    canonicalMixedKernelThreeTerms R p q x z

private theorem actual_zero_passive_input_jointly_measurable
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Measurable (fun v : ℍ × ℂ => canonicalPassiveWeightedKernelInput R p q v.1 0 v.2) := by
  have hμ : Measurable (fun z : ℍ => harmonicPlane R p q z) := by
    have heq : (fun z : ℍ => harmonicPlane R p q z) = NativeHarmonicBeltrami.coefficient R p q :=
      funext (harmonicPlane_eq_coefficient R p q)
    rw [heq]
    exact (NativeHarmonicBeltrami.coefficient_continuous R p hp q).measurable
  have hF0 : canonicalBiparameterFamily R p q 0 0 = id := by
    simpa only [map_zero] using
      (canonicalBiparameterFamily_diagonal R p q 0).trans (canonicalFamily_zero R p q)
  have hdz0 : dz (id : ℂ → ℂ) = fun _ => 1 := by
    funext y
    simp only [dz, fderiv_id, ContinuousLinearMap.id_apply]
    rw [I_mul_I]
    ring
  have hm : Measurable (fun v : ℍ × ℍ =>
      harmonicPlane R p q v.2 / ((v.2 : ℂ) - conj (v.1 : ℂ)) ^ 2) := by
    exact (hμ.comp measurable_snd).div
      (((UpperHalfPlane.measurable_coe.comp measurable_snd).sub
        (Complex.continuous_conj.measurable.comp
          (UpperHalfPlane.measurable_coe.comp measurable_fst))).pow_const 2)
  simpa only [canonicalPassiveWeightedKernelInput, hF0, hdz0, id_eq, mul_one] using
    measurable_upperExtension_parameter
      (f := fun z η : ℍ => harmonicPlane R p q η / ((η : ℂ) - conj (z : ℂ)) ^ 2) hm

/-- The actual zero-parameter inner Hilbert value is jointly measurable.
The first variable is its nonsingular anchor and the second is its radial
principal-value evaluation point. -/
theorem canonicalPassiveWeightedKernelInput_zero_hilbert_jointly_measurable
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Measurable (fun v : ℍ × ℍ =>
      hilbertHSmooth (canonicalPassiveWeightedKernelInput R p q v.1 0) v.2) := by
  have hH := actual_zero_passive_input_jointly_measurable R p hp q
  have hInner (ρ η : ℍ) : SourceKernel.PrincipalValueExists
      (canonicalPassiveWeightedKernelInput R p q ρ 0) η := by
    obtain ⟨εL, _, hεL, _, hLp⟩ :=
      canonicalPassiveWeightedKernelInput_uniform_memLp_two R p hp q ρ
    obtain ⟨εS, hεS, hs⟩ := actual_passive_weighted_input_spatial_smooth R p hp q ρ
    exact SourceKernel.principalValueExists_of_memLp_contDiffOn_upper _
      (hLp 0 (by simpa only [norm_zero] using hεL)).1
      ((hs 0 (by simpa only [norm_zero] using hεS)).of_le (by simp)) η
  generalize hinput : canonicalPassiveWeightedKernelInput R p q = U at *
  exact measurable_radial_hilbert_parameter
    (f := fun (v : ℍ × ℍ) (y : ℂ) => U v.1 0 y)
    (x := fun v : ℍ × ℍ => (v.2 : ℂ))
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (UpperHalfPlane.measurable_coe.comp measurable_snd) (fun v => hInner v.1 v.2)

/-- The actual reflected inner input is jointly measurable, with its fixed
upper evaluation point first and its zero-extended plane variable second. -/
theorem actual_reflected_inner_input_jointly_measurable
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Measurable (fun v : ℍ × ℂ => SourceKernel.upperExtension
      (fun a : ℍ => harmonicPlane R p q a *
        conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p q a 0) v.1)) v.2) := by
  have hμ : Measurable (fun a : ℍ => harmonicPlane R p q a) := by
    simpa only [harmonicPlane_eq_coefficient] using
      (NativeHarmonicBeltrami.coefficient_continuous R p hp q).measurable
  have hP := canonicalPassiveWeightedKernelInput_zero_hilbert_jointly_measurable R p hp q
  exact measurable_reflected_input
    (fun a : ℍ => harmonicPlane R p q a)
    (fun a b : ℍ => hilbertHSmooth (canonicalPassiveWeightedKernelInput R p q a 0) b) hμ hP

/-- The three-term expression is jointly measurable in the two original
spatial variables. Each Hilbert value is obtained from its genuine radial
principal value, with no point evaluation of an Lp equivalence class. -/
theorem canonicalMixedKernelThreeTermIntegrand_measurable
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q qtest : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Measurable (fun v : ℍ × ℍ => canonicalMixedKernelThreeTermIntegrand R p q qtest v.1 v.2) := by
  have hμ (q₀ : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
      Measurable (fun z : ℍ => harmonicPlane R p q₀ z) := by
    have heq : (fun z : ℍ => harmonicPlane R p q₀ z) = NativeHarmonicBeltrami.coefficient R p q₀ :=
      funext (harmonicPlane_eq_coefficient R p q₀)
    rw [heq]
    exact (NativeHarmonicBeltrami.coefficient_continuous R p hp q₀).measurable
  have hμq := hμ q
  have hμtest := hμ qtest
  have hInput := canonicalPassiveWeightedKernelInput_zero_hilbert_jointly_measurable R p hp q
  have hOuterPV (z x : ℍ) : SourceKernel.PrincipalValueExists
      (SourceKernel.upperExtension (fun η : ℍ => harmonicPlane R p q η *
        conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput R p q η 0) z))) x :=
    (canonicalBiparameterKernel_mixed_ordered_principal_values_of_commutator R p hcomm hp q z).2.2.1 x
  simpa only [canonicalMixedKernelThreeTermIntegrand, canonicalMixedKernelThreeTerms,
    mixedThreeTermsInput] using
    mixedThreeTermsInput_measurable
      (fun a : ℍ => harmonicPlane R p q a) (fun a : ℍ => harmonicPlane R p qtest a)
      (fun a b : ℍ => hilbertHSmooth (canonicalPassiveWeightedKernelInput R p q a 0) b)
      hμq hμtest hInput hOuterPV

private theorem actual_mixed_derivative_jointly_measurable
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q qtest : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    Measurable (fun v : ℍ × ℍ => deriv (fun s : ℂ => deriv (fun t : ℂ =>
      canonicalBiparameterKernelIntegrand R p q qtest s t v.1 v.2) 0) 0) := by
  obtain ⟨E₁, _, hE₁, _, hjoint, _⟩ :=
    canonicalBiparameterKernel_common_ae_double_circle_control R p hp q qtest ∅ isCompact_empty
  obtain ⟨E₂, hE₂, hhol⟩ := actual_cross_kernel_separately_holomorphic R p hp q
  have hdir (s : ℂ) (hs : s ∈ ball (0 : ℂ) E₂) (x z : ℍ) :
      DifferentiableAt ℂ (fun t =>
        canonicalBiparameterKernelIntegrand R p q qtest s t x z) 0 := by
    have hK := ((hhol z x).2 s hs).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hE₂))
    exact (hK.pow 2).mul_const (conj (harmonicPlane R p qtest z))
  have hfinite (x z : ℍ) : DifferentiableAt ℂ (fun s : ℂ => deriv (fun t : ℂ =>
      canonicalBiparameterKernelIntegrand R p q qtest s t x z) 0) 0 :=
    (canonicalBiparameterKernelIntegrand_mixed_parameter_order R p hp q qtest x z).differentiableAt
  generalize hkernel : canonicalBiparameterKernelIntegrand R p q qtest = g at *
  let E := min E₁ E₂
  have hE : 0 < E := lt_min hE₁ hE₂
  let G := fun s t : ℂ => fun v : ℍ × ℍ => g s t v.1 v.2
  have hGm (s t : ℂ) (hs : s ∈ ball (0 : ℂ) E) (ht : t ∈ ball (0 : ℂ) E) :
      Measurable (G s t) := by
    let ss : ball (0 : ℂ) E₁ := ⟨s, ball_subset_ball (min_le_left _ _) hs⟩
    let tt : ball (0 : ℂ) E₁ := ⟨t, ball_subset_ball (min_le_left _ _) ht⟩
    exact hjoint.comp ((measurable_const : Measurable (fun _ : ℍ × ℍ => ss)).prodMk
      ((measurable_const : Measurable (fun _ : ℍ × ℍ => tt)).prodMk measurable_id))
  have hGt (s : ℂ) (hs : s ∈ ball (0 : ℂ) E) (v : ℍ × ℍ) :
      DifferentiableAt ℂ (fun t => G s t v) 0 :=
    hdir s (ball_subset_ball (min_le_right _ _) hs) v.1 v.2
  let A := fun s : ℂ => fun v : ℍ × ℍ => deriv (fun t : ℂ => G s t v) 0
  have hAm (s : ℂ) (hs : s ∈ ball (0 : ℂ) E) : Measurable (A s) :=
    measurable_parameter_deriv_zero hE (fun t ht => hGm s t hs ht) (hGt s hs)
  exact measurable_parameter_deriv_zero hE hAm (fun v => hfinite v.1 v.2)

/-- In the parameter order of the original inner-integral derivative, the
mixed kernel equals its three-term expression on a joint full-measure set.
The resulting section identity holds for almost every original outer point. -/
theorem canonicalBiparameterKernelIntegrand_mixed_three_terms_joint_ae
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q qtest : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    ∀ᵐ x : ℍ ∂flatArea, ∀ᵐ z : ℍ ∂flatArea,
      deriv (fun s : ℂ => deriv (fun t : ℂ =>
        canonicalBiparameterKernelIntegrand R p q qtest s t x z) 0) 0 =
        canonicalMixedKernelThreeTermIntegrand R p q qtest x z := by
  let : SigmaFinite flatArea := source_flatArea_sigmaFinite
  let M := fun x z : ℍ => deriv (fun s : ℂ => deriv (fun t : ℂ =>
    canonicalBiparameterKernelIntegrand R p q qtest s t x z) 0) 0
  let B := canonicalMixedKernelThreeTermIntegrand R p q qtest
  have hm : Measurable (fun v : ℍ × ℍ => M v.1 v.2) :=
    actual_mixed_derivative_jointly_measurable R p hp q qtest
  have hb : Measurable (fun v : ℍ × ℍ => B v.1 v.2) :=
    canonicalMixedKernelThreeTermIntegrand_measurable R p hcomm hp q qtest
  have hfixed (z : ℍ) : ∀ᵐ x : ℍ ∂flatArea, M x z = B x z := by
    obtain ⟨_, _, _, hsource⟩ :=
      canonicalBiparameterKernelIntegrand_mixed_three_terms_of_commutator R p hcomm hp q qtest z
    filter_upwards [hsource] with x hx
    have horder := canonicalBiparameterKernelIntegrand_mixed_parameter_order R p hp q qtest x z
    have hvalue := horder.deriv.trans hx.2.2.deriv
    simpa only [M, B, canonicalMixedKernelThreeTermIntegrand,
      canonicalMixedKernelThreeTerms, upperIntegral_eq_flat] using hvalue
  exact (Measure.ae_ae_comm (μ := flatArea) (ν := flatArea)
    (p := fun x z : ℍ => M x z = B x z) (measurableSet_eq_fun hm hb)).2
      (Eventually.of_forall hfixed)

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
