module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeBersPointwiseConvergence
public import LowDimensionalTopology.Geometry.Quasiconformal.NormalizedSolutionAEContinuity
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Almost-everywhere coefficient convergence in the original Bers norm

The actual normalized solutions converge locally uniformly. Their lower-plane
holomorphic derivatives converge by Mathlib's existing Cauchy theorem, so
their actual Schwarzians converge pointwise. The finite-dimensional evaluation
lemma then gives convergence in the unchanged weighted supremum norm, for
the same original uniformizing group.

The normalized solutions, meromorphic Schwarzian convention, and source
coefficient realization are Wu Xiaobin's LiZhongQC APIs, Apache-2.0, at the
fixed revision `1c0d5473c020b66ed5106331a38a61536760b9b2`.
See `THIRD_PARTY_NOTICES.md` and the retained external license.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller

open LiZhongQC Surfaces

private theorem schwarzian_third_deriv
    {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) :
    schwarzian f z =
      (deriv (deriv (deriv f)) z * deriv f z -
          deriv (deriv f) z * deriv (deriv f) z) / (deriv f z) ^ 2 -
        (1 / 2 : ℂ) * (deriv (deriv f) z / deriv f z) ^ 2 := by
  have hq := hf.deriv.deriv.differentiableAt.hasDerivAt.fun_div
    hf.deriv.differentiableAt.hasDerivAt hd
  rw [schwarzian_of_analyticAt hf, schwarzianHol, hq.deriv]

/-- The original meromorphic Schwarzian is evaluated on the actual finite
holomorphic lower-plane maps; all three derivatives are their true derivatives. -/
theorem normalizedSolution_schwarzian_tendsto_of_ae
    {μn : ℕ → BeltramiH} {μ : BeltramiH} {k : ℝ}
    (hk₀ : 0 ≤ k) (hk : k < 1)
    (hμn : ∀ n, IsBeltramiCoeff (μn n).val univ k)
    (hμ : IsBeltramiCoeff μ.val univ k)
    (hconv : ∀ᵐ z, Tendsto (fun n => (μn n).val z) atTop (𝓝 (μ.val z)))
    {z : ℂ} (hz : z ∈ lowerHalf) :
    Tendsto (fun n => schwarzian (normalizedSolution (μn n).val) z) atTop
      (𝓝 (schwarzian (normalizedSolution μ.val) z)) := by
  let Fn : ℕ → ℂ → ℂ := fun n => normalizedSolution (μn n).val
  let f : ℂ → ℂ := normalizedSolution μ.val
  have hFn : ∀ n, DifferentiableOn ℂ (Fn n) lowerHalf :=
    fun n => (ut_conformal_lowerHalf (μn n)).1
  have hf : DifferentiableOn ℂ f lowerHalf := (ut_conformal_lowerHalf μ).1
  have hlim : TendstoLocallyUniformlyOn Fn f atTop lowerHalf :=
    (Quasiconformal.normalizedSolution_tendstoLocallyUniformly_of_ae
      hk₀ hk hμn hμ hconv).tendstoLocallyUniformlyOn
  have h₁ : TendstoLocallyUniformlyOn (fun n => deriv (Fn n)) (deriv f)
      atTop lowerHalf :=
    hlim.deriv (Eventually.of_forall hFn) isOpen_lowerHalf
  have h₂ : TendstoLocallyUniformlyOn (fun n => deriv (deriv (Fn n)))
      (deriv (deriv f)) atTop lowerHalf :=
    h₁.deriv (Eventually.of_forall fun n => (hFn n).deriv isOpen_lowerHalf)
      isOpen_lowerHalf
  have h₃ : TendstoLocallyUniformlyOn (fun n => deriv (deriv (deriv (Fn n))))
      (deriv (deriv (deriv f))) atTop lowerHalf :=
    h₂.deriv (Eventually.of_forall fun n =>
      ((hFn n).deriv isOpen_lowerHalf).deriv isOpen_lowerHalf) isOpen_lowerHalf
  have hAn : ∀ n, AnalyticAt ℂ (Fn n) z :=
    fun n => (hFn n).analyticAt (isOpen_lowerHalf.mem_nhds hz)
  have hA : AnalyticAt ℂ f z := hf.analyticAt (isOpen_lowerHalf.mem_nhds hz)
  have hdn : ∀ n, deriv (Fn n) z ≠ 0 := fun n =>
    deriv_ne_zero_of_injOn isOpen_lowerHalf (hFn n)
      (ut_conformal_lowerHalf (μn n)).2.1 hz
  have hd : deriv f z ≠ 0 :=
    deriv_ne_zero_of_injOn isOpen_lowerHalf hf (ut_conformal_lowerHalf μ).2.1 hz
  have heq : (fun n => schwarzian (Fn n) z) = fun n =>
      (deriv (deriv (deriv (Fn n))) z * deriv (Fn n) z -
          deriv (deriv (Fn n)) z * deriv (deriv (Fn n)) z) /
          (deriv (Fn n) z) ^ 2 -
        (1 / 2 : ℂ) * (deriv (deriv (Fn n)) z / deriv (Fn n) z) ^ 2 :=
    funext fun n => schwarzian_third_deriv (hAn n) (hdn n)
  change Tendsto (fun n => schwarzian (Fn n) z) atTop (𝓝 (schwarzian f z))
  rw [heq, schwarzian_third_deriv hA hd]
  have h₁z := h₁.tendsto_at hz
  have h₂z := h₂.tendsto_at hz
  have h₃z := h₃.tendsto_at hz
  exact (((h₃z.mul h₁z).sub (h₂z.mul h₂z)).div
    (h₁z.pow 2) (pow_ne_zero 2 hd)).sub
      (((h₂z.div h₁z hd).pow 2).const_mul (1 / 2 : ℂ))

namespace BersWeighted

open GammaMeasurableBeltrami

universe u

/-- A.e. convergence in the original compatible coefficient classes, with a
common subunit bound, gives convergence in the SAME group's weighted Bers norm.
The original closed surface supplies the finite-dimensional conclusion. -/
theorem automorphicProjection_tendsto_of_ae
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {μn : ℕ → Ball Γ} {μ : Ball Γ} {k : ℝ}
    (hk₀ : 0 ≤ k) (hk : k < 1)
    (hboundn : ∀ n, ‖(μn n).val‖ ≤ k) (hbound : ‖μ.val‖ ≤ k)
    (hconv : ∀ᵐ z : ℍ,
      Tendsto (fun n => (μn n).val.val z) atTop (𝓝 (μ.val.val z))) :
    Tendsto (fun n => automorphicProjection hΓ (μn n).val) atTop
      (𝓝 (automorphicProjection hΓ μ.val)) := by
  have hn : ∀ n, IsBeltramiCoeff (planeRepresentative (μn n).val.val) univ k := by
    intro n
    have h := planeRepresentative_isBeltramiCoeff_univ (μn n).val.val
    exact ⟨h.1, h.2.mono fun z hz => hz.trans (hboundn n)⟩
  have h₀ : IsBeltramiCoeff (planeRepresentative μ.val.val) univ k := by
    have h := planeRepresentative_isBeltramiCoeff_univ μ.val.val
    exact ⟨h.1, h.2.mono fun z hz => hz.trans hbound⟩
  have hupper : ∀ᵐ z ∂(volume.restrict upperHalf),
      Tendsto (fun n => planeRepresentative (μn n).val.val z) atTop
        (𝓝 (planeRepresentative μ.val.val z)) := by
    apply ae_plane_iff.mpr
    simpa only [planeRepresentative_coe] using hconv
  have hplane : ∀ᵐ z : ℂ,
      Tendsto (fun n => planeRepresentative (μn n).val.val z) atTop
        (𝓝 (planeRepresentative μ.val.val z)) := by
    filter_upwards [(ae_restrict_iff' isOpen_upperHalf.measurableSet).mp hupper]
      with z hz
    by_cases hzU : z ∈ upperHalf
    · exact hz hzU
    · simp only [planeRepresentative_off _ hzU]
      exact tendsto_const_nhds
  apply tendsto_of_pointwise_of_uniformization R hg hgenus hΓ hp
  intro z hz
  have hs := normalizedSolution_schwarzian_tendsto_of_ae
    (μn := fun n => (toSourceGamma (μn n)).val) (μ := (toSourceGamma μ).val)
    hk₀ hk hn h₀ hplane hz
  have heq (ν : Ball Γ) :
      ((automorphicProjection hΓ ν.val).toSource : ℂ → ℂ) z =
        schwarzian (normalizedSolution (planeRepresentative ν.val.val)) z := by
    rw [automorphicProjection_toSource hΓ ν.val (Ball.norm_lt_one ν) hz,
      bersFunction, indicator_of_mem hz]
  simpa only [toSourceGamma, heq] using hs

end BersWeighted
end LowDimensionalTopology.Geometry.Teichmuller
