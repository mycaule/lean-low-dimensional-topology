module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedKernelVariation
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The two finite parameter orders of the actual kernel

Uniform scalar Cauchy estimates exchange the two ordinary complex parameter
derivatives. This concerns a fixed pair of spatial points; no singular
integration order is changed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter MeasureTheory Topology Metric
open scoped ComplexConjugate UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces GammaMeasurableBeltrami LiZhongQC

private theorem bounded_parameter_derivative_exchange
    {F : ℂ → ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hfirst : ∀ t ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (fun s => F s t) (ball 0 r))
    (hsecond : ∀ s ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (F s) (ball 0 r))
    (hbound : ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, ‖F s t‖ ≤ M) :
    HasDerivAt (fun t : ℂ => deriv (fun s : ℂ => F s t) 0)
      (deriv (fun s : ℂ => deriv (F s) 0) 0) 0 := by
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hlocal : ∀ s₀ ∈ ball (0 : ℂ) r, ∀ t₀ ∈ ball (0 : ℂ) r,
      ∃ δ > 0, ball s₀ δ ⊆ ball (0 : ℂ) r ∧ ball t₀ δ ⊆ ball (0 : ℂ) r ∧
        ∃ B : ℝ, ∀ s ∈ ball s₀ δ, ∀ t ∈ ball t₀ δ, ‖F s t‖ ≤ B := by
    intro s₀ hs₀ t₀ ht₀
    obtain ⟨a, ha, hsa⟩ := Metric.isOpen_iff.mp isOpen_ball s₀ hs₀
    obtain ⟨b, hb, htb⟩ := Metric.isOpen_iff.mp isOpen_ball t₀ ht₀
    refine ⟨min a b, lt_min ha hb,
      (ball_subset_ball (min_le_left _ _)).trans hsa,
      (ball_subset_ball (min_le_right _ _)).trans htb, M, ?_⟩
    intro s hs t ht
    exact hbound s (hsa (ball_subset_ball (min_le_left _ _) hs))
      t (htb (ball_subset_ball (min_le_right _ _) ht))
  have hDholo (t : ℂ) (ht : t ∈ ball (0 : ℂ) (r / 2)) :
      DifferentiableOn ℂ (fun s => deriv (F s) t) (ball 0 r) :=
    bB_h0_deriv_holo hfirst hsecond hlocal t
      (ball_subset_ball (by linarith : r / 2 ≤ r) ht)
  have hDbound (t : ℂ) (ht : t ∈ ball (0 : ℂ) (r / 2))
      (s : ℂ) (hs : s ∈ ball (0 : ℂ) r) : ‖deriv (F s) t‖ ≤ M / (r / 2) := by
    have hsub : closedBall t (r / 2) ⊆ ball (0 : ℂ) r := by
      intro u hu
      rw [mem_closedBall] at hu
      rw [mem_ball] at ht ⊢
      linarith [dist_triangle u t 0]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      ((hsecond s hs).diffContOnCl_ball hsub)
      (fun u hu => hbound s hs u (hsub (sphere_subset_closedBall hu)))
  let Q : ℂ → ℂ → ℂ := fun s t => (F s t - F 0 t) / s
  let Q' : ℂ → ℂ → ℂ := fun s t => (deriv (F s) t - deriv (F 0) t) / s
  let A : ℂ → ℂ := fun t => deriv (fun s : ℂ => F s t) 0
  let D : ℂ → ℂ := fun t => deriv (fun s : ℂ => deriv (F s) t) 0
  have hQ' : TendstoUniformlyOn Q' D (𝓝[≠] (0 : ℂ)) (ball (0 : ℂ) (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun s : ℂ => 8 * (M / (r / 2)) / r ^ 2 * ‖s‖)
        (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using
        ((continuous_norm.tendsto (0 : ℂ)).const_mul
          (8 * (M / (r / 2)) / r ^ 2)).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (half_pos hr))]
      with s hsε hsne hs t ht
    have hs0 : s ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hsne
    rw [dist_eq_norm, norm_sub_rev]
    have hest : ‖Q' s t - D t‖ ≤ 8 * (M / (r / 2)) / r ^ 2 * ‖s‖ := by
      simpa only [Q', D, zero_add] using
        bB_h0_diffQuot_le hr (hDholo t ht) (hDbound t ht) hs0
          (mem_ball_zero_iff.mp hs)
    exact hest.trans_lt hsε
  have hQ : ∀ᶠ s : ℂ in 𝓝[≠] (0 : ℂ), ∀ t ∈ ball (0 : ℂ) (r / 2),
      HasDerivAt (Q s) (Q' s t) t := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with s hs t ht
    have ht' : t ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith : r / 2 ≤ r) ht
    exact (((hsecond s hs).differentiableAt (isOpen_ball.mem_nhds ht')).hasDerivAt.sub
      ((hsecond 0 hz).differentiableAt (isOpen_ball.mem_nhds ht')).hasDerivAt).div_const s
  have hpoint : ∀ t ∈ ball (0 : ℂ) (r / 2),
      Tendsto (fun s : ℂ => Q s t) (𝓝[≠] 0) (𝓝 (A t)) := by
    intro t ht
    have ht' : t ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith : r / 2 ≤ r) ht
    simpa only [Q, A, zero_add, div_eq_mul_inv, smul_eq_mul, mul_comm] using
      ((hfirst t ht').differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.tendsto_slope_zero
  simpa only [A, D] using
    (hasDerivAt_of_tendstoUniformlyOn (g := A) (g' := D) isOpen_ball hQ' hQ hpoint
      (mem_ball_self (half_pos hr)))

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The actual kernel integrand has its active-after-passive derivative with
value equal to its passive-after-active derivative. Both are ordinary finite
parameter derivatives at the same fixed spatial points. -/
theorem canonicalBiparameterKernelIntegrand_mixed_parameter_order
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q qtest : HolomorphicQuadraticDifferential R.toRiemannAtlas) (x z : ℍ) :
    let G := fun s t : ℂ => canonicalBiparameterKernelIntegrand R p q qtest s t x z
    HasDerivAt (fun s : ℂ => deriv (fun t : ℂ => G s t) 0)
      (deriv (fun t : ℂ => deriv (fun s : ℂ => G s t) 0) 0) 0 := by
  dsimp only
  obtain ⟨εH, hεH, hhol⟩ := actual_cross_kernel_separately_holomorphic R p hp q
  obtain ⟨εB, M, hεB, _hM, hbound⟩ := actual_cross_kernel_uniform_scalar_bound R p hp q z x
  let a : ℂ := conj (z : ℂ)
  let K := fun s t : ℂ =>
    dz (canonicalBiparameterFamily R p q s t) x *
      dz (canonicalBiparameterFamily R p q s t) a /
      (canonicalBiparameterFamily R p q s t x -
        canonicalBiparameterFamily R p q s t a) ^ 2
  let G := fun s t : ℂ => K s t ^ 2 * conj (harmonicPlane R p qtest z)
  let ε := min εH εB
  have hε : 0 < ε := lt_min hεH hεB
  have hfirst (t : ℂ) (ht : t ∈ ball (0 : ℂ) ε) :
      DifferentiableOn ℂ (fun s => G s t) (ball 0 ε) :=
    ((((hhol z x).1 t (ball_subset_ball (min_le_left _ _) ht)).mono
      (ball_subset_ball (min_le_left _ _))).fun_pow 2).mul_const _
  have hsecond (s : ℂ) (hs : s ∈ ball (0 : ℂ) ε) :
      DifferentiableOn ℂ (G s) (ball 0 ε) :=
    ((((hhol z x).2 s (ball_subset_ball (min_le_left _ _) hs)).mono
      (ball_subset_ball (min_le_left _ _))).fun_pow 2).mul_const _
  have hb (s : ℂ) (hs : s ∈ ball (0 : ℂ) ε)
      (t : ℂ) (ht : t ∈ ball (0 : ℂ) ε) :
      ‖G s t‖ ≤ M ^ 2 * ‖harmonicPlane R p qtest z‖ := by
    have hK : ‖K s t‖ ≤ M := hbound s t
      ((mem_ball_zero_iff.mp hs).trans_le (min_le_right _ _))
      ((mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _))
    have hsq : ‖K s t‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (K s t)]
    simpa only [G, norm_mul, norm_pow, norm_conj] using
      mul_le_mul_of_nonneg_right hsq (norm_nonneg (harmonicPlane R p qtest z))
  exact bounded_parameter_derivative_exchange (F := fun t s => G s t) hε
    hsecond hfirst (fun t ht s hs => hb s hs t ht)

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
