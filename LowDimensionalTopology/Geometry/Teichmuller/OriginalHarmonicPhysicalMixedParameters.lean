module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedInnerExchange
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedKernelVariation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicDirectionLines
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicLineCoefficientIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic.Ring

/-!
# Physical mixed derivatives of the actual pulled kernel

Only two scalar parameter directions are used. Cauchy bounds make the
required partial derivatives continuous, so the existing partial-derivative
criterion applies before restriction to the physical diagonal. Dominated
parameter derivatives pass through the unchanged full-H integral.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter MeasureTheory Topology Metric
open scoped UpperHalfPlane ComplexConjugate BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces GammaMeasurableBeltrami LiZhongQC WeilPetersson

private theorem physical_flatArea_sigmaFinite : SigmaFinite flatArea := by
  let : IsFiniteMeasureOnCompacts flatArea :=
    IsFiniteMeasureOnCompacts.comap' volume UpperHalfPlane.continuous_coe
      UpperHalfPlane.measurableEmbedding_coe
  infer_instance

private theorem scalar_cauchy_deriv_bound {f : ℂ → ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hb : ∀ t ∈ ball (0 : ℂ) r, ‖f t‖ ≤ M)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (r / 2)) :
    ‖deriv f t‖ ≤ M / (r / 2) := by
  have hsub : closedBall t (r / 2) ⊆ ball (0 : ℂ) r := by
    intro u hu
    rw [mem_closedBall] at hu
    rw [mem_ball] at ht ⊢
    linarith [dist_triangle u t 0]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (hf.diffContOnCl_ball hsub) (fun u hu => hb u (hsub (sphere_subset_closedBall hu)))

private theorem scalar_biparameter_lipschitz
    {F : ℂ → ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hfirst : ∀ t ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (fun s => F s t) (ball 0 r))
    (hsecond : ∀ s ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (F s) (ball 0 r))
    (hb : ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, ‖F s t‖ ≤ M) :
    LipschitzOnWith (Real.nnabs (2 * (M / (r / 2))))
      (fun x : ℂ × ℂ => F x.1 x.2)
      (ball (0 : ℂ) (r / 2) ×ˢ ball (0 : ℂ) (r / 2)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_ball_self hr) 0 (mem_ball_self hr))
  have hC : 0 ≤ M / (r / 2) := by positivity
  have hhalf : r / 2 ≤ r := by linarith
  have h₁ (t : ℂ) (ht : t ∈ ball (0 : ℂ) (r / 2))
      (x y : ℂ) (hx : x ∈ ball (0 : ℂ) (r / 2))
      (hy : y ∈ ball (0 : ℂ) (r / 2)) :
      dist (F x t) (F y t) ≤ (M / (r / 2)) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_ball (0 : ℂ) (r / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hfirst t (ball_subset_ball hhalf ht)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hhalf hz)))
      (fun z hz => scalar_cauchy_deriv_bound hr
        (hfirst t (ball_subset_ball hhalf ht))
        (fun s hs => hb s hs t (ball_subset_ball hhalf ht)) hz) hy hx
  have h₂ (s : ℂ) (hs : s ∈ ball (0 : ℂ) (r / 2))
      (x y : ℂ) (hx : x ∈ ball (0 : ℂ) (r / 2))
      (hy : y ∈ ball (0 : ℂ) (r / 2)) :
      dist (F s x) (F s y) ≤ (M / (r / 2)) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_ball (0 : ℂ) (r / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hsecond s (ball_subset_ball hhalf hs)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hhalf hz)))
      (fun z hz => scalar_cauchy_deriv_bound hr
        (hsecond s (ball_subset_ball hhalf hs)) (hb s (ball_subset_ball hhalf hs)) hz) hy hx
  apply LipschitzOnWith.of_dist_le_mul
  rintro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
  rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg (by norm_num) hC)]
  have hd₁ : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd₂ : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  calc
    dist (F x.1 x.2) (F y.1 y.2) ≤
        dist (F x.1 x.2) (F y.1 x.2) + dist (F y.1 x.2) (F y.1 y.2) :=
      dist_triangle _ _ _
    _ ≤ (M / (r / 2)) * dist x.1 y.1 + (M / (r / 2)) * dist x.2 y.2 :=
      add_le_add (h₁ x.2 hx₂ x.1 y.1 hx₁ hy₁) (h₂ y.1 hy₁ x.2 y.2 hx₂ hy₂)
    _ ≤ 2 * (M / (r / 2)) * dist x y := by
      nlinarith [mul_le_mul_of_nonneg_left hd₁ hC, mul_le_mul_of_nonneg_left hd₂ hC]

private theorem scalar_biparameter_local_bound
    {F : ℂ → ℂ → ℂ} {r M : ℝ}
    (hb : ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, ‖F s t‖ ≤ M) :
    ∀ s₀ ∈ ball (0 : ℂ) r, ∀ t₀ ∈ ball (0 : ℂ) r,
      ∃ δ > 0, ball s₀ δ ⊆ ball (0 : ℂ) r ∧
        ball t₀ δ ⊆ ball (0 : ℂ) r ∧
        ∃ B : ℝ, ∀ s ∈ ball s₀ δ, ∀ t ∈ ball t₀ δ, ‖F s t‖ ≤ B := by
  intro s₀ hs₀ t₀ ht₀
  obtain ⟨b, hb0, hbP⟩ := Metric.isOpen_iff.mp isOpen_ball s₀ hs₀
  obtain ⟨c, hc, hcP⟩ := Metric.isOpen_iff.mp isOpen_ball t₀ ht₀
  refine ⟨min b c, lt_min hb0 hc,
    (ball_subset_ball (min_le_left _ _)).trans hbP,
    (ball_subset_ball (min_le_right _ _)).trans hcP, M, ?_⟩
  intro s hs t ht
  exact hb s (hbP (ball_subset_ball (min_le_left _ _) hs))
    t (hcP (ball_subset_ball (min_le_right _ _) ht))

private theorem scalar_biparameter_fderiv
    {F : ℂ → ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hfirst : ∀ t ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (fun s => F s t) (ball 0 r))
    (hsecond : ∀ s ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (F s) (ball 0 r))
    (hb : ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, ‖F s t‖ ≤ M)
    {s t : ℂ} (hs : s ∈ ball (0 : ℂ) (r / 4))
    (ht : t ∈ ball (0 : ℂ) (r / 4)) :
    HasFDerivAt (fun x : ℂ × ℂ => F x.1 x.2)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun u => F u t) s)).coprod
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv (F s) t))) (s, t) := by
  let A := fun s t : ℂ => deriv (fun u => F u t) s
  let B := fun s t : ℂ => deriv (F s) t
  have hhalf : r / 2 ≤ r := by linarith
  have hAl (s t : ℂ) (hs : s ∈ ball (0 : ℂ) (r / 2))
      (ht : t ∈ ball (0 : ℂ) (r / 2)) : ‖A s t‖ ≤ M / (r / 2) :=
    scalar_cauchy_deriv_bound hr (hfirst t (ball_subset_ball hhalf ht))
      (fun u hu => hb u hu t (ball_subset_ball hhalf ht)) hs
  have hBl (s t : ℂ) (hs : s ∈ ball (0 : ℂ) (r / 2))
      (ht : t ∈ ball (0 : ℂ) (r / 2)) : ‖B s t‖ ≤ M / (r / 2) :=
    scalar_cauchy_deriv_bound hr (hsecond s (ball_subset_ball hhalf hs))
      (hb s (ball_subset_ball hhalf hs)) ht
  have hAholo := bB_h0_deriv_holo (F := fun t s => F s t)
    hsecond hfirst (scalar_biparameter_local_bound (fun t ht s hs => hb s hs t ht))
  have hBholo := bB_h0_deriv_holo hfirst hsecond (scalar_biparameter_local_bound hb)
  have hAfirst (t : ℂ) (ht : t ∈ ball (0 : ℂ) (r / 2)) :
      DifferentiableOn ℂ (fun s => A s t) (ball 0 (r / 2)) :=
    ((hfirst t (ball_subset_ball hhalf ht)).deriv isOpen_ball).mono (ball_subset_ball hhalf)
  have hAsecond (s : ℂ) (hs : s ∈ ball (0 : ℂ) (r / 2)) :
      DifferentiableOn ℂ (A s) (ball 0 (r / 2)) :=
    (hAholo s (ball_subset_ball hhalf hs)).mono (ball_subset_ball hhalf)
  have hBfirst (t : ℂ) (ht : t ∈ ball (0 : ℂ) (r / 2)) :
      DifferentiableOn ℂ (fun s => B s t) (ball 0 (r / 2)) :=
    (hBholo t (ball_subset_ball hhalf ht)).mono (ball_subset_ball hhalf)
  have hBsecond (s : ℂ) (hs : s ∈ ball (0 : ℂ) (r / 2)) :
      DifferentiableOn ℂ (B s) (ball 0 (r / 2)) :=
    ((hsecond s (ball_subset_ball hhalf hs)).deriv isOpen_ball).mono (ball_subset_ball hhalf)
  have hopen : IsOpen (ball (0 : ℂ) ((r / 2) / 2) ×ˢ
      ball (0 : ℂ) ((r / 2) / 2)) := isOpen_ball.prod isOpen_ball
  have hmem : (s, t) ∈ ball (0 : ℂ) ((r / 2) / 2) ×ˢ
      ball (0 : ℂ) ((r / 2) / 2) := by
    have hrr : (r / 2) / 2 = r / 4 := by ring
    simpa only [hrr, Set.mem_prod] using And.intro hs ht
  have hAc : ContinuousAt (fun x : ℂ × ℂ => A x.1 x.2) (s, t) :=
    (scalar_biparameter_lipschitz (half_pos hr) hAfirst hAsecond
      (fun s hs t ht => hAl s t hs ht)).continuousOn.continuousAt
      (hopen.mem_nhds hmem)
  have hBc : ContinuousAt (fun x : ℂ × ℂ => B x.1 x.2) (s, t) :=
    (scalar_biparameter_lipschitz (half_pos hr) hBfirst hBsecond
      (fun s hs t ht => hBl s t hs ht)).continuousOn.continuousAt
      (hopen.mem_nhds hmem)
  have hnear : ∀ᶠ x : ℂ × ℂ in 𝓝 (s, t),
      x ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r := by
    apply (isOpen_ball.prod isOpen_ball).mem_nhds
    exact ⟨ball_subset_ball (by linarith) hs, ball_subset_ball (by linarith) ht⟩
  exact (hasStrictFDerivAt_uncurry_coprod (f := F)
    (f₁ := fun s t => ContinuousLinearMap.toSpanSingleton ℂ (A s t))
    (f₂ := fun s t => ContinuousLinearMap.toSpanSingleton ℂ (B s t))
    (hnear.mono (fun x hx =>
      ((hfirst x.2 hx.2).differentiableAt (isOpen_ball.mem_nhds hx.1)).hasDerivAt.hasFDerivAt))
    (hnear.mono (fun x hx =>
      ((hsecond x.1 hx.1).differentiableAt (isOpen_ball.mem_nhds hx.2)).hasDerivAt.hasFDerivAt))
    ((ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).continuous.continuousAt.comp hAc)
    ((ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).continuous.continuousAt.comp hBc)).hasFDerivAt

private theorem scalar_diagonal_fderiv
    {F : ℂ → ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hfirst : ∀ t ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (fun s => F s t) (ball 0 r))
    (hsecond : ∀ s ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (F s) (ball 0 r))
    (hb : ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, ‖F s t‖ ≤ M)
    {s : ℂ} (hs : s ∈ ball (0 : ℂ) (r / 4)) :
    HasFDerivAt (fun u : ℂ => F u (conj u))
      ((Complex.reCLM.smulRight
          (deriv (fun u => F u (conj s)) s + deriv (F s) (conj s))) +
        Complex.imCLM.smulRight
          (Complex.I * deriv (fun u => F u (conj s)) s -
            Complex.I * deriv (F s) (conj s))) s := by
  have hts : conj s ∈ ball (0 : ℂ) (r / 4) := by
    simpa only [mem_ball_zero_iff, norm_conj] using hs
  have h := (scalar_biparameter_fderiv hr hfirst hsecond hb hs hts).restrictScalars ℝ
  have hdiag := (hasFDerivAt_id s).prodMk Complex.conjCLE.hasFDerivAt
  apply (h.comp s hdiag).congr_fderiv
  ext a
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private theorem scalar_diagonal_wirtinger
    {F : ℂ → ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hfirst : ∀ t ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (fun s => F s t) (ball 0 r))
    (hsecond : ∀ s ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (F s) (ball 0 r))
    (hb : ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, ‖F s t‖ ≤ M)
    {s : ℂ} (hs : s ∈ ball (0 : ℂ) (r / 4)) :
    dz (fun u => F u (conj u)) s = deriv (fun u => F u (conj s)) s ∧
      dzbar (fun u => F u (conj u)) s = deriv (F s) (conj s) := by
  have h := scalar_diagonal_fderiv hr hfirst hsecond hb hs
  constructor
  · rw [dz, h.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, zero_smul, one_smul, add_zero, zero_add]
    ring_nf; simp only [Complex.I_sq]; ring
  · rw [dzbar, h.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, zero_smul, one_smul, add_zero, zero_add]
    ring_nf; simp only [Complex.I_sq]; ring

private theorem scalar_diagonal_mixed
    {F : ℂ → ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hfirst : ∀ t ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (fun s => F s t) (ball 0 r))
    (hsecond : ∀ s ∈ ball (0 : ℂ) r,
      DifferentiableOn ℂ (F s) (ball 0 r))
    (hb : ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, ‖F s t‖ ≤ M) :
    dz (fun s => dzbar (fun u => F u (conj u)) s) 0 =
      deriv (fun s => deriv (F s) 0) 0 := by
  let B := fun s t : ℂ => deriv (F s) t
  have hhalf : r / 2 ≤ r := by linarith
  have hBholo := bB_h0_deriv_holo hfirst hsecond (scalar_biparameter_local_bound hb)
  have hBfirst (t : ℂ) (ht : t ∈ ball (0 : ℂ) (r / 2)) :
      DifferentiableOn ℂ (fun s => B s t) (ball 0 (r / 2)) :=
    (hBholo t (ball_subset_ball hhalf ht)).mono (ball_subset_ball hhalf)
  have hBsecond (s : ℂ) (hs : s ∈ ball (0 : ℂ) (r / 2)) :
      DifferentiableOn ℂ (B s) (ball 0 (r / 2)) :=
    ((hsecond s (ball_subset_ball hhalf hs)).deriv isOpen_ball).mono (ball_subset_ball hhalf)
  have hBb (s t : ℂ) (hs : s ∈ ball (0 : ℂ) (r / 2))
      (ht : t ∈ ball (0 : ℂ) (r / 2)) : ‖B s t‖ ≤ M / (r / 2) :=
    scalar_cauchy_deriv_bound hr (hsecond s (ball_subset_ball hhalf hs))
      (hb s (ball_subset_ball hhalf hs)) ht
  have heq : (fun s => dzbar (fun u => F u (conj u)) s) =ᶠ[𝓝 (0 : ℂ)]
      fun s => B s (conj s) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by positivity : 0 < r / 4)] with s hs
    exact (scalar_diagonal_wirtinger hr hfirst hsecond hb hs).2
  calc
    dz (fun s => dzbar (fun u => F u (conj u)) s) 0 =
        dz (fun s => B s (conj s)) 0 := by simp only [dz, heq.fderiv_eq]
    _ = deriv (fun s => deriv (F s) 0) 0 := by
      simpa only [B, map_zero] using
        (scalar_diagonal_wirtinger (half_pos hr) hBfirst hBsecond
          (fun s hs t ht => hBb s t hs ht)
          (mem_ball_self (by positivity : 0 < (r / 2) / 4))).1

private theorem scalar_deriv_aestronglyMeasurable
    {F : ℂ → ℍ → ℂ} {r : ℝ} {a : ℂ} (ha : a ∈ ball (0 : ℂ) r)
    (hm : ∀ s ∈ ball (0 : ℂ) r, AEStronglyMeasurable (F s) flatArea)
    (hd : ∀ᵐ ζ : ℍ ∂flatArea, DifferentiableAt ℂ (fun s => F s ζ) a) :
    AEStronglyMeasurable (fun ζ : ℍ => deriv (fun s => F s ζ) a) flatArea := by
  classical
  obtain ⟨b, hb⟩ := Filter.exists_seq_tendsto (𝓝[≠] (0 : ℂ))
  let Q : ℕ → ℍ → ℂ := fun n ζ =>
    if a + b n ∈ ball (0 : ℂ) r then
      (b n)⁻¹ * (F (a + b n) ζ - F a ζ) else 0
  have hQ (n : ℕ) : AEStronglyMeasurable (Q n) flatArea := by
    by_cases hn : a + b n ∈ ball (0 : ℂ) r
    · simpa only [Q, ite_eq_left hn] using
        ((hm (a + b n) hn).fun_sub (hm a ha)).const_mul ((b n)⁻¹)
    · simpa only [Q, ite_eq_right hn] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℍ => (0 : ℂ)) flatArea)
  have hsmall : ∀ᶠ n in atTop, a + b n ∈ ball (0 : ℂ) r := by
    have ht : Tendsto (fun n => a + b n) atTop (𝓝 a) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (hb.mono_right nhdsWithin_le_nhds)
    exact ht.eventually (isOpen_ball.mem_nhds ha)
  apply aestronglyMeasurable_of_tendsto_ae atTop hQ
  filter_upwards [hd] with ζ hζ
  have hlim := hζ.hasDerivAt.tendsto_slope_zero.comp hb
  apply (tendsto_congr' (show (fun n => Q n ζ) =ᶠ[atTop]
    (fun n => (b n)⁻¹ * (F (a + b n) ζ - F a ζ)) from
      hsmall.mono (fun n hn => ite_eq_left hn))).2
  simpa only [smul_eq_mul, Function.comp_def] using hlim


universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

private theorem physical_kernel_separately_holomorphic
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (qdir qtest : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ζ : ℍ,
      (∀ t : ℂ, ‖t‖ < ε → DifferentiableOn ℂ
        (fun s => canonicalBiparameterKernelIntegrand R p qdir qtest s t z ζ) (ball 0 ε)) ∧
      (∀ s : ℂ, ‖s‖ < ε → DifferentiableOn ℂ
        (fun t => canonicalBiparameterKernelIntegrand R p qdir qtest s t z ζ) (ball 0 ε)) := by
  obtain ⟨ε, hε, hhol⟩ := actual_cross_kernel_separately_holomorphic R p hp qdir
  refine ⟨ε, hε, ?_⟩
  intro z ζ
  constructor
  · intro t ht
    simpa only [canonicalBiparameterKernelIntegrand] using
      (((hhol ζ z).1 t (mem_ball_zero_iff.mpr ht)).fun_pow 2).mul_const
        (conj (harmonicPlane R p qtest (ζ : ℂ)))
  · intro s hs
    simpa only [canonicalBiparameterKernelIntegrand] using
      (((hhol ζ z).2 s (mem_ball_zero_iff.mpr hs)).fun_pow 2).mul_const
        (conj (harmonicPlane R p qtest (ζ : ℂ)))

private theorem physical_kernel_integral_separately_holomorphic
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (qdir qtest : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (K : Set ℍ) (hK : IsCompact K) :
    let P := fun s t : ℂ => fun z : ℍ => ∫ ζ : ℍ,
      canonicalBiparameterKernelIntegrand R p qdir qtest s t z ζ ∂flatArea
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ z ∈ K,
      (∀ t ∈ ball (0 : ℂ) a,
        DifferentiableOn ℂ (fun s => P s t z) (ball 0 a)) ∧
      (∀ s ∈ ball (0 : ℂ) a,
        DifferentiableOn ℂ (fun t => P s t z) (ball 0 a)) ∧
      ∀ s ∈ ball (0 : ℂ) a, ∀ t ∈ ball (0 : ℂ) a, ‖P s t z‖ ≤ C := by
  dsimp only
  obtain ⟨E₁, C, hE₁, hC, hjoint, hcontrol⟩ :=
    canonicalBiparameterKernel_common_ae_double_circle_control R p hp qdir qtest K hK
  obtain ⟨E₂, hE₂, hhol⟩ := physical_kernel_separately_holomorphic R p hp qdir qtest
  generalize hkernel : canonicalBiparameterKernelIntegrand R p qdir qtest = g at *
  let E := min E₁ E₂
  have hE : 0 < E := lt_min hE₁ hE₂
  let r := E / 2
  have hr : 0 < r := half_pos hE
  have hrE : r < E := half_lt_self hE
  let a := r / 2
  have ha : 0 < a := half_pos hr
  have haE₁ : a < E₁ := (half_lt_self hr).trans (hrE.trans_le (min_le_left _ _))
  have haE₂ : a < E₂ := (half_lt_self hr).trans (hrE.trans_le (min_le_right _ _))
  let G := fun s t : ℂ => fun z ζ : ℍ =>
    g s t z ζ
  have hGm (s t : ℂ) (hs : s ∈ ball (0 : ℂ) a)
      (ht : t ∈ ball (0 : ℂ) a) (z : ℍ) : Measurable (G s t z) := by
    let ss : ball (0 : ℂ) E₁ := ⟨s,
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hs).trans haE₁)⟩
    let tt : ball (0 : ℂ) E₁ := ⟨t,
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp ht).trans haE₁)⟩
    have hin : Measurable (fun ζ : ℍ => (ss, (tt, (z, ζ)))) :=
      measurable_const.prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact hjoint.comp hin
  have hfirst (ζ z : ℍ) (t : ℂ) (ht : t ∈ ball (0 : ℂ) a) :
      DifferentiableOn ℂ (fun s => G s t z ζ) (ball 0 a) :=
    ((hhol z ζ).1 t ((mem_ball_zero_iff.mp ht).trans haE₂)).mono
      (ball_subset_ball haE₂.le)
  have hsecond (ζ z : ℍ) (s : ℂ) (hs : s ∈ ball (0 : ℂ) a) :
      DifferentiableOn ℂ (fun t => G s t z ζ) (ball 0 a) :=
    ((hhol z ζ).2 s ((mem_ball_zero_iff.mp hs).trans haE₂)).mono
      (ball_subset_ball haE₂.le)
  have hhalf : a / 2 ≤ a := by linarith
  refine ⟨a / 2, 4 * C, half_pos ha, by positivity, ?_⟩
  intro z hz
  obtain ⟨m, _, _, _, _, hmi, hmC, _, _, _, _, hb⟩ :=
    hcontrol r hr (hrE.trans_le (min_le_left _ _)) z hz
  have hbound : ∀ᵐ ζ : ℍ ∂flatArea, ∀ s ∈ ball (0 : ℂ) a,
      ∀ t ∈ ball (0 : ℂ) a, ‖G s t z ζ‖ ≤ 4 * m ζ := by
    filter_upwards [hb] with ζ hζ s hs t ht
    exact (hζ.2.2 s t (mem_ball_zero_iff.mp hs).le (mem_ball_zero_iff.mp ht).le).1
  have hint (s t : ℂ) (hs : s ∈ ball (0 : ℂ) a) (ht : t ∈ ball (0 : ℂ) a) :
      Integrable (G s t z) flatArea :=
    (hmi.const_mul 4).mono' (hGm s t hs ht z).aestronglyMeasurable
      (hbound.mono (fun ζ hζ => hζ s hs t ht))
  refine ⟨?_, ?_, ?_⟩
  · intro t ht s hs
    have ht' := ball_subset_ball hhalf ht
    have hs' := ball_subset_ball hhalf hs
    have hdm : AEStronglyMeasurable
        (fun ζ : ℍ => deriv (fun s : ℂ => G s t z ζ) s) flatArea := by
      apply scalar_deriv_aestronglyMeasurable hs'
        (fun u hu => (hGm u t hu ht' z).aestronglyMeasurable)
      exact Eventually.of_forall (fun ζ =>
        (hfirst ζ z t ht').differentiableAt (isOpen_ball.mem_nhds hs'))
    have hdb : ∀ᵐ ζ : ℍ ∂flatArea, ∀ u ∈ ball (0 : ℂ) (a / 2),
        ‖deriv (fun s : ℂ => G s t z ζ) u‖ ≤ (4 * m ζ) / (a / 2) := by
      filter_upwards [hbound] with ζ hζ u hu
      exact scalar_cauchy_deriv_bound ha (hfirst ζ z t ht')
        (fun x hx => hζ x hx t ht') hu
    have hdiff : ∀ᵐ ζ : ℍ ∂flatArea, ∀ u ∈ ball (0 : ℂ) (a / 2),
        HasDerivAt (fun s : ℂ => G s t z ζ)
          (deriv (fun s : ℂ => G s t z ζ) u) u :=
      Eventually.of_forall (fun ζ u hu =>
        ((hfirst ζ z t ht').differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball hhalf hu))).hasDerivAt)
    obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u ζ => G u t z ζ)
      (F' := fun u ζ => deriv (fun s : ℂ => G s t z ζ) u)
      (bound := fun ζ => (4 * m ζ) / (a / 2))
      (isOpen_ball.mem_nhds hs)
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hs) (fun u hu =>
        (hGm u t (ball_subset_ball hhalf hu) ht' z).aestronglyMeasurable))
      (hint s t hs' ht') hdm hdb ((hmi.const_mul 4).div_const (a / 2)) hdiff
    exact hd.differentiableAt.differentiableWithinAt
  · intro s hs t ht
    have hs' := ball_subset_ball hhalf hs
    have ht' := ball_subset_ball hhalf ht
    have hdm : AEStronglyMeasurable
        (fun ζ : ℍ => deriv (fun t : ℂ => G s t z ζ) t) flatArea := by
      apply scalar_deriv_aestronglyMeasurable ht'
        (fun u hu => (hGm s u hs' hu z).aestronglyMeasurable)
      exact Eventually.of_forall (fun ζ =>
        (hsecond ζ z s hs').differentiableAt (isOpen_ball.mem_nhds ht'))
    have hdb : ∀ᵐ ζ : ℍ ∂flatArea, ∀ u ∈ ball (0 : ℂ) (a / 2),
        ‖deriv (fun t : ℂ => G s t z ζ) u‖ ≤ (4 * m ζ) / (a / 2) := by
      filter_upwards [hbound] with ζ hζ u hu
      exact scalar_cauchy_deriv_bound ha (hsecond ζ z s hs') (hζ s hs') hu
    have hdiff : ∀ᵐ ζ : ℍ ∂flatArea, ∀ u ∈ ball (0 : ℂ) (a / 2),
        HasDerivAt (fun t : ℂ => G s t z ζ)
          (deriv (fun t : ℂ => G s t z ζ) u) u :=
      Eventually.of_forall (fun ζ u hu =>
        ((hsecond ζ z s hs').differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball hhalf hu))).hasDerivAt)
    obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u ζ => G s u z ζ)
      (F' := fun u ζ => deriv (fun t : ℂ => G s t z ζ) u)
      (bound := fun ζ => (4 * m ζ) / (a / 2))
      (isOpen_ball.mem_nhds ht)
      (Filter.mem_of_superset (isOpen_ball.mem_nhds ht) (fun u hu =>
        (hGm s u hs' (ball_subset_ball hhalf hu) z).aestronglyMeasurable))
      (hint s t hs' ht') hdm hdb ((hmi.const_mul 4).div_const (a / 2)) hdiff
    exact hd.differentiableAt.differentiableWithinAt
  · intro s hs t ht
    calc
      ‖∫ ζ : ℍ, G s t z ζ ∂flatArea‖ ≤ ∫ ζ : ℍ, 4 * m ζ ∂flatArea :=
        norm_integral_le_of_norm_le (hmi.const_mul 4)
          (hbound.mono (fun ζ hζ => hζ s (ball_subset_ball hhalf hs)
            t (ball_subset_ball hhalf ht)))
      _ = 4 * ∫ ζ : ℍ, m ζ ∂flatArea := integral_const_mul _ _
      _ ≤ 4 * C := mul_le_mul_of_nonneg_left hmC (by norm_num)

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami HarmonicFirstVariation QuadraticBergman
open LiZhongQC WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ)

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "q" => nativeWeilPeterssonHarmonicFrame R hp hg hgenus hΓ
local notation "ψ" => nativeWeilPeterssonPulledQuadratic R hp hg hgenus hΓ

private theorem pulled_line_eq_actual_kernel_integral
    (j : I) (v : E) (s : ℂ) (z : ℍ) :
    ψ j (s • v) z = (12 / (Real.pi : ℂ)) * ∫ ζ : ℍ,
      canonicalBiparameterKernelIntegrand R p (∑ i, conj (v i) • q i) (q j)
        s (conj s) z ζ ∂flatArea := by
  have hmap := UpperHalfPlane.measurableEmbedding_coe.integral_map (μ := flatArea)
    (canonicalBiparameterKernelIntegrand R p (∑ i, conj (v i) • q i) (q j)
      s (conj s) z)
  rw [map_flat_coe] at hmap
  simpa only [nativeWeilPeterssonPulledQuadratic, nativeWeilPeterssonDeformationKernel,
    coordinateFamily_complex_line, canonicalBiparameterKernelIntegrand,
    canonicalBiparameterFamily_diagonal] using
    congrArg (fun w : ℂ => (12 / (Real.pi : ℂ)) * w) hmap

/-- The unchanged full-H inner integral is a measurable, locally bounded
separate complexification of the original pulled quadratic on every line.
Its compact control is the one needed by the outer coefficient integral. -/
theorem nativeWeilPeterssonPulledQuadratic_line_complexification
    (j : I) (v : E) (K : Set ℍ) (hK : IsCompact K) :
    let Q := ∑ i, conj (v i) • q i
    let P := fun s t : ℂ => fun z : ℍ => ∫ ζ : ℍ,
      canonicalBiparameterKernelIntegrand R p Q (q j) s t z ζ ∂flatArea
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      (∀ s ∈ ball (0 : ℂ) ε, ∀ t ∈ ball (0 : ℂ) ε, Measurable (P s t)) ∧
      (∀ z ∈ K,
        (∀ t ∈ ball (0 : ℂ) ε,
          DifferentiableOn ℂ (fun s => P s t z) (ball 0 ε)) ∧
        (∀ s ∈ ball (0 : ℂ) ε,
          DifferentiableOn ℂ (fun t => P s t z) (ball 0 ε)) ∧
        ∀ s ∈ ball (0 : ℂ) ε, ∀ t ∈ ball (0 : ℂ) ε, ‖P s t z‖ ≤ C) ∧
      ∀ s : ℂ, ∀ z : ℍ, ψ j (s • v) z = (12 / (Real.pi : ℂ)) * P s (conj s) z := by
  let : SigmaFinite flatArea := HarmonicFirstVariation.physical_flatArea_sigmaFinite
  dsimp only
  let Q := ∑ i, conj (v i) • q i
  obtain ⟨E₀, _, hE, _, hjoint, _⟩ :=
    canonicalBiparameterKernel_common_ae_double_circle_control R p hp Q (q j) K hK
  obtain ⟨a, C, ha, hC, hcontrol⟩ :=
    HarmonicFirstVariation.physical_kernel_integral_separately_holomorphic R p hp Q (q j) K hK
  let ε := min E₀ a
  have heE : ε ≤ E₀ := min_le_left _ _
  have hea : ε ≤ a := min_le_right _ _
  refine ⟨ε, C, lt_min hE ha, hC, ?_, ?_, ?_⟩
  · intro s hs t ht
    let ss : ball (0 : ℂ) E₀ := ⟨s, ball_subset_ball heE hs⟩
    let tt : ball (0 : ℂ) E₀ := ⟨t, ball_subset_ball heE ht⟩
    have hin : Measurable (fun x : ℍ × ℍ => (ss, (tt, x))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    exact (hjoint.comp hin).stronglyMeasurable.integral_prod_right'.measurable
  · intro z hz
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      exact ((hcontrol z hz).1 t (ball_subset_ball hea ht)).mono (ball_subset_ball hea)
    · intro s hs
      exact ((hcontrol z hz).2.1 s (ball_subset_ball hea hs)).mono (ball_subset_ball hea)
    · intro s hs t ht
      exact (hcontrol z hz).2.2 s (ball_subset_ball hea hs) t (ball_subset_ball hea ht)
  · exact pulled_line_eq_actual_kernel_integral R hp hg hgenus hΓ j v

/-- The physical mixed derivative of the unchanged pulled quadratic along
each original finite complex line equals its actual mixed full-H kernel
integral. The derivative integrand has one compactly uniform L1 bound. -/
theorem nativeWeilPeterssonPulledQuadratic_line_mixed_inner
    (j : I) (v : E) (K : Set ℍ) (hK : IsCompact K) :
    let Q := ∑ i, conj (v i) • q i
    let G := fun s t : ℂ => fun z ζ : ℍ =>
      canonicalBiparameterKernelIntegrand R p Q (q j) s t z ζ
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K,
      Integrable (fun ζ : ℍ =>
        deriv (fun s : ℂ => deriv (fun t : ℂ => G s t z ζ) 0) 0) flatArea ∧
      dz (fun s : ℂ => dzbar (fun u : ℂ => ψ j (u • v) z) s) 0 =
        (12 / (Real.pi : ℂ)) * ∫ ζ : ℍ,
          deriv (fun s : ℂ => deriv (fun t : ℂ => G s t z ζ) 0) 0 ∂flatArea ∧
      (∫ ζ : ℍ, ‖deriv (fun s : ℂ => deriv (fun t : ℂ => G s t z ζ) 0) 0‖
        ∂flatArea) ≤ B := by
  classical
  dsimp only
  let Q := ∑ i, conj (v i) • q i
  let G := fun s t : ℂ => fun z ζ : ℍ =>
    canonicalBiparameterKernelIntegrand R p Q (q j) s t z ζ
  obtain ⟨ε, B₁, B₂, hε, _hB₁, hB₂, hmixed⟩ :=
    canonicalBiparameterKernel_mixed_inner_parameter_exchange R p hp Q (q j) K hK
  obtain ⟨a, C, ha, _hC, hP⟩ :=
    HarmonicFirstVariation.physical_kernel_integral_separately_holomorphic R p hp Q (q j) K hK
  refine ⟨B₂, hB₂, ?_⟩
  intro z hz
  let P := fun s t : ℂ => ∫ ζ : ℍ, G s t z ζ ∂flatArea
  let c : ℂ := 12 / (Real.pi : ℂ)
  have hfirst (t : ℂ) (ht : t ∈ ball (0 : ℂ) a) :
      DifferentiableOn ℂ (fun s => c * P s t) (ball 0 a) :=
    ((hP z hz).1 t ht).const_mul c
  have hsecond (s : ℂ) (hs : s ∈ ball (0 : ℂ) a) :
      DifferentiableOn ℂ (fun t => c * P s t) (ball 0 a) :=
    ((hP z hz).2.1 s hs).const_mul c
  have hb (s : ℂ) (hs : s ∈ ball (0 : ℂ) a) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) a) : ‖c * P s t‖ ≤ ‖c‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hP z hz).2.2 s hs t ht) (norm_nonneg c)
  have hphysical := HarmonicFirstVariation.scalar_diagonal_mixed ha hfirst hsecond hb
  have hdt : (fun s : ℂ => deriv (fun t : ℂ => c * P s t) 0) =ᶠ[𝓝 0]
      fun s : ℂ => c * deriv (fun t : ℂ => P s t) 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hε] with s hs
    have hd := ((hmixed z hz).1 s hs).2.1
    rw [(hd.const_mul c).deriv, hd.deriv]
  have hdd : HasDerivAt (fun s : ℂ => deriv (fun t : ℂ => P s t) 0)
      (∫ ζ : ℍ, deriv (fun s : ℂ => deriv (fun t : ℂ => G s t z ζ) 0) 0 ∂flatArea) 0 :=
    (hmixed z hz).2.2.1
  have hscaled := (hdd.const_mul c).congr_of_eventuallyEq hdt
  have hfun : (fun s : ℂ => ψ j (s • v) z) = fun s : ℂ => c * P s (conj s) := by
    funext s
    exact pulled_line_eq_actual_kernel_integral R hp hg hgenus hΓ j v s z
  refine ⟨(hmixed z hz).2.1, ?_, (hmixed z hz).2.2.2⟩
  rw [hfun]
  exact hphysical.trans hscaled.deriv

private theorem outer_deriv_aestronglyMeasurable
    {μ : Measure ℍ} {F : ℂ → ℍ → ℂ} {r : ℝ} {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) r)
    (hm : ∀ s ∈ ball (0 : ℂ) r, AEStronglyMeasurable (F s) μ)
    (hd : ∀ᵐ z : ℍ ∂μ, DifferentiableAt ℂ (fun s => F s z) a) :
    AEStronglyMeasurable (fun z : ℍ => deriv (fun s => F s z) a) μ := by
  classical
  obtain ⟨b, hb⟩ := Filter.exists_seq_tendsto (𝓝[≠] (0 : ℂ))
  let Q : ℕ → ℍ → ℂ := fun n z =>
    if a + b n ∈ ball (0 : ℂ) r then
      (b n)⁻¹ * (F (a + b n) z - F a z) else 0
  have hQ (n : ℕ) : AEStronglyMeasurable (Q n) μ := by
    by_cases hn : a + b n ∈ ball (0 : ℂ) r
    · simpa only [Q, ite_eq_left hn] using
        ((hm (a + b n) hn).fun_sub (hm a ha)).const_mul ((b n)⁻¹)
    · simpa only [Q, ite_eq_right hn] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℍ => (0 : ℂ)) μ)
  have hsmall : ∀ᶠ n in atTop, a + b n ∈ ball (0 : ℂ) r := by
    have ht : Tendsto (fun n => a + b n) atTop (𝓝 a) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (hb.mono_right nhdsWithin_le_nhds)
    exact ht.eventually (isOpen_ball.mem_nhds ha)
  apply aestronglyMeasurable_of_tendsto_ae atTop hQ
  filter_upwards [hd] with z hz
  have hlim := hz.hasDerivAt.tendsto_slope_zero.comp hb
  apply (tendsto_congr' (show (fun n => Q n z) =ᶠ[atTop]
    (fun n => (b n)⁻¹ * (F (a + b n) z - F a z)) from
      hsmall.mono (fun n hn => ite_eq_left hn))).2
  simpa only [smul_eq_mul, Function.comp_def] using hlim

private theorem finite_region_holomorphic_integral
    {μ : Measure ℍ} [IsFiniteMeasure μ] {F : ℂ → ℍ → ℂ} {r M : ℝ}
    (hr : 0 < r)
    (hm : ∀ s ∈ ball (0 : ℂ) r, AEStronglyMeasurable (F s) μ)
    (hd : ∀ᵐ z : ℍ ∂μ, DifferentiableOn ℂ (fun s => F s z) (ball 0 r))
    (hb : ∀ᵐ z : ℍ ∂μ, ∀ s ∈ ball (0 : ℂ) r, ‖F s z‖ ≤ M)
    {s : ℂ} (hs : s ∈ ball (0 : ℂ) (r / 2)) :
    Integrable (F s) μ ∧
      Integrable (fun z : ℍ => deriv (fun u => F u z) s) μ ∧
      HasDerivAt (fun u : ℂ => ∫ z : ℍ, F u z ∂μ)
        (∫ z : ℍ, deriv (fun u => F u z) s ∂μ) s := by
  have hhalf : r / 2 ≤ r := by linarith
  have hs' := ball_subset_ball hhalf hs
  have hfi : Integrable (F s) μ := (integrable_const M).mono' (hm s hs')
    (hb.mono (fun z hz => hz s hs'))
  have hdm : AEStronglyMeasurable (fun z : ℍ => deriv (fun u => F u z) s) μ :=
    outer_deriv_aestronglyMeasurable hs' hm
      (hd.mono (fun z hz => hz.differentiableAt (isOpen_ball.mem_nhds hs')))
  have hdb : ∀ᵐ z : ℍ ∂μ, ∀ u ∈ ball (0 : ℂ) (r / 2),
      ‖deriv (fun u => F u z) u‖ ≤ M / (r / 2) := by
    filter_upwards [hd, hb] with z hdz hbz u hu
    exact HarmonicFirstVariation.scalar_cauchy_deriv_bound hr hdz hbz hu
  have hdiff : ∀ᵐ z : ℍ ∂μ, ∀ u ∈ ball (0 : ℂ) (r / 2),
      HasDerivAt (fun u => F u z) (deriv (fun u => F u z) u) u :=
    hd.mono (fun z hz u hu =>
      (hz.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hhalf hu))).hasDerivAt)
  obtain ⟨hdi, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun u z => deriv (fun u => F u z) u)
    (bound := fun _ : ℍ => M / (r / 2)) (isOpen_ball.mem_nhds hs)
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hs) (fun u hu =>
      hm u (ball_subset_ball hhalf hu)))
    hfi hdm hdb (integrable_const _) hdiff
  exact ⟨hfi, hdi, hderiv⟩

variable (hfree : ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "h" => nativeWeilPeterssonLocalCoefficient
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)

/-- The mixed derivative of the original native WP coefficient along each
finite complex line passes through its genuine compact-region outer integral.
The nearby outer integrands and the mixed outer integrand are independently
integrable, with one uniform local bound on the same compact closure. -/
theorem nativeWeilPeterssonLocalCoefficient_line_mixed_second_integral
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F)
    (hcompact : IsCompact (closure F)) (j k : I) (v : E) :
    let Q := ∑ i, conj (v i) • q i
    let G := fun s t : ℂ => fun z ζ : ℍ =>
      canonicalBiparameterKernelIntegrand R p Q (q k) s t z ζ
    let P := fun s t : ℂ => fun z : ℍ => ∫ ζ : ℍ, G s t z ζ ∂flatArea
    ∃ ε M : ℝ, 0 < ε ∧ 0 ≤ M ∧
      (∀ s ∈ ball (0 : ℂ) ε, ∀ t ∈ ball (0 : ℂ) ε,
        IntegrableOn (fun z : ℍ => harmonicPlane R p (q j) z * P s t z) F flatArea ∧
        ∀ z ∈ closure F, ‖harmonicPlane R p (q j) z * P s t z‖ ≤ M) ∧
      IntegrableOn (fun z : ℍ => harmonicPlane R p (q j) z *
        ∫ ζ : ℍ, deriv (fun s : ℂ => deriv (fun t : ℂ => G s t z ζ) 0) 0
          ∂flatArea) F flatArea ∧
      dz (fun s : ℂ => dzbar (fun u : ℂ => h j k (u • v)) s) 0 =
        (12 / (Real.pi : ℂ)) * ∫ z in F, harmonicPlane R p (q j) z *
          (∫ ζ : ℍ, deriv (fun s : ℂ => deriv (fun t : ℂ => G s t z ζ) 0) 0
            ∂flatArea) ∂flatArea := by
  classical
  dsimp only
  let Q := ∑ i, conj (v i) • q i
  let G := fun s t : ℂ => fun z ζ : ℍ =>
    canonicalBiparameterKernelIntegrand R p Q (q k) s t z ζ
  let P := fun s t : ℂ => fun z : ℍ => ∫ ζ : ℍ, G s t z ζ ∂flatArea
  let b : ℍ → ℂ := fun z => harmonicPlane R p (q j) z
  let U := fun s t : ℂ => fun z : ℍ => b z * P s t z
  let m : Measure ℍ := flatArea.restrict F
  let c : ℂ := 12 / (Real.pi : ℂ)
  let X := fun s t : ℂ => ∫ z : ℍ, U s t z ∂m
  let : IsFiniteMeasureOnCompacts flatArea :=
    IsFiniteMeasureOnCompacts.comap' volume UpperHalfPlane.continuous_coe
      UpperHalfPlane.measurableEmbedding_coe
  have hFlt : flatArea F < ⊤ :=
    (measure_mono (subset_closure : F ⊆ closure F)).trans_lt
      (hcompact.measure_lt_top (μ := flatArea))
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hFlt.ne
  have hFae : ∀ᵐ z : ℍ ∂m, z ∈ F := ae_restrict_mem hF.1.measurableSet
  obtain ⟨ε, C, hε, hC, hPm, hP, hdiag⟩ :=
    nativeWeilPeterssonPulledQuadratic_line_complexification
      R hp hg hgenus hΓ k v (closure F) hcompact
  obtain ⟨Mb, hMb, hb⟩ := uniformizedQuadratic_weightedBound R p hp (q j)
  have hbcont : Continuous b := by
    have heq : b = NativeHarmonicBeltrami.coefficient R p (q j) :=
      funext (fun z => harmonicPlane_eq_coefficient R p (q j) z)
    rw [heq]
    exact NativeHarmonicBeltrami.coefficient_continuous R p hp (q j)
  have hbn (z : ℍ) : ‖b z‖ ≤ Mb := by
    simpa only [b, harmonicPlane_eq_coefficient, NativeHarmonicBeltrami.norm_coefficient,
      UpperHalfPlane.coe_im] using hb (z : ℂ) z.im_pos
  let M := Mb * C
  have hM : 0 ≤ M := mul_nonneg hMb hC
  have hUm (s t : ℂ) (hs : s ∈ ball (0 : ℂ) ε)
      (ht : t ∈ ball (0 : ℂ) ε) : AEStronglyMeasurable (U s t) m :=
    (hbcont.measurable.fun_mul (hPm s hs t ht)).aestronglyMeasurable
  have hUb (s t : ℂ) (hs : s ∈ ball (0 : ℂ) ε) (ht : t ∈ ball (0 : ℂ) ε)
      (z : ℍ) (hz : z ∈ closure F) : ‖U s t z‖ ≤ M := by
    rw [show U s t z = b z * P s t z from rfl, norm_mul]
    exact mul_le_mul (hbn z) ((hP z hz).2.2 s hs t ht) (norm_nonneg _) hMb
  have hUi (s t : ℂ) (hs : s ∈ ball (0 : ℂ) ε)
      (ht : t ∈ ball (0 : ℂ) ε) : Integrable (U s t) m :=
    (integrable_const M).mono' (hUm s t hs ht)
      (hFae.mono (fun z hz => hUb s t hs ht z (subset_closure hz)))
  have hUfirst (z : ℍ) (hz : z ∈ closure F) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) ε) :
      DifferentiableOn ℂ (fun s => U s t z) (ball 0 ε) :=
    ((hP z hz).1 t ht).const_mul (b z)
  have hUsecond (z : ℍ) (hz : z ∈ closure F) (s : ℂ)
      (hs : s ∈ ball (0 : ℂ) ε) :
      DifferentiableOn ℂ (fun t => U s t z) (ball 0 ε) :=
    ((hP z hz).2.1 s hs).const_mul (b z)
  have hhalf : ε / 2 ≤ ε := by linarith
  have hXd₁ (t : ℂ) (ht : t ∈ ball (0 : ℂ) (ε / 2))
      (s : ℂ) (hs : s ∈ ball (0 : ℂ) (ε / 2)) :
      Integrable (U s t) m ∧
        Integrable (fun z : ℍ => deriv (fun s => U s t z) s) m ∧
        HasDerivAt (fun s => X s t)
          (∫ z : ℍ, deriv (fun s => U s t z) s ∂m) s :=
    finite_region_holomorphic_integral hε
      (fun u hu => hUm u t hu (ball_subset_ball hhalf ht))
      (hFae.mono (fun z hz => hUfirst z (subset_closure hz) t (ball_subset_ball hhalf ht)))
      (hFae.mono (fun z hz u hu =>
        hUb u t hu (ball_subset_ball hhalf ht) z (subset_closure hz))) hs
  have hXd₂ (s : ℂ) (hs : s ∈ ball (0 : ℂ) (ε / 2))
      (t : ℂ) (ht : t ∈ ball (0 : ℂ) (ε / 2)) :
      Integrable (U s t) m ∧
        Integrable (fun z : ℍ => deriv (fun t => U s t z) t) m ∧
        HasDerivAt (fun t => X s t)
          (∫ z : ℍ, deriv (fun t => U s t z) t ∂m) t :=
    finite_region_holomorphic_integral hε
      (fun u hu => hUm s u (ball_subset_ball hhalf hs) hu)
      (hFae.mono (fun z hz => hUsecond z (subset_closure hz) s (ball_subset_ball hhalf hs)))
      (hFae.mono (fun z hz u hu =>
        hUb s u (ball_subset_ball hhalf hs) hu z (subset_closure hz))) ht
  let B := ∫ z : ℍ, M ∂m
  have hXb (s t : ℂ) (hs : s ∈ ball (0 : ℂ) (ε / 2))
      (ht : t ∈ ball (0 : ℂ) (ε / 2)) : ‖X s t‖ ≤ B :=
    norm_integral_le_of_norm_le (integrable_const M)
      (hFae.mono (fun z hz =>
        hUb s t (ball_subset_ball hhalf hs) (ball_subset_ball hhalf ht) z (subset_closure hz)))
  have hXfirst (t : ℂ) (ht : t ∈ ball (0 : ℂ) (ε / 2)) :
      DifferentiableOn ℂ (fun s => c * X s t) (ball 0 (ε / 2)) := by
    have hd : DifferentiableOn ℂ (fun s => X s t) (ball 0 (ε / 2)) :=
      fun s hs => (hXd₁ t ht s hs).2.2.differentiableAt.differentiableWithinAt
    exact hd.const_mul c
  have hXsecond (s : ℂ) (hs : s ∈ ball (0 : ℂ) (ε / 2)) :
      DifferentiableOn ℂ (fun t => c * X s t) (ball 0 (ε / 2)) := by
    have hd : DifferentiableOn ℂ (fun t => X s t) (ball 0 (ε / 2)) :=
      fun t ht => (hXd₂ s hs t ht).2.2.differentiableAt.differentiableWithinAt
    exact hd.const_mul c
  have hXcb (s : ℂ) (hs : s ∈ ball (0 : ℂ) (ε / 2)) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) (ε / 2)) : ‖c * X s t‖ ≤ ‖c‖ * B := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hXb s t hs ht) (norm_nonneg c)
  have hphysical := HarmonicFirstVariation.scalar_diagonal_mixed
    (half_pos hε) hXfirst hXsecond hXcb
  let A := fun s : ℂ => fun z : ℍ => deriv (fun t : ℂ => U s t z) 0
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) ε := mem_ball_self hε
  have hzeroHalf : (0 : ℂ) ∈ ball (0 : ℂ) (ε / 2) := mem_ball_self (half_pos hε)
  have hAm (s : ℂ) (hs : s ∈ ball (0 : ℂ) ε) : AEStronglyMeasurable (A s) m :=
    outer_deriv_aestronglyMeasurable hzero (fun t ht => hUm s t hs ht)
      (hFae.mono (fun z hz =>
        (hUsecond z (subset_closure hz) s hs).differentiableAt (isOpen_ball.mem_nhds hzero)))
  have hAb : ∀ᵐ z : ℍ ∂m, ∀ s ∈ ball (0 : ℂ) ε, ‖A s z‖ ≤ M / (ε / 2) := by
    filter_upwards [hFae] with z hz s hs
    exact HarmonicFirstVariation.scalar_cauchy_deriv_bound hε
      (hUsecond z (subset_closure hz) s hs)
      (fun t ht => hUb s t hs ht z (subset_closure hz)) hzeroHalf
  have hAholo : ∀ᵐ z : ℍ ∂m,
      DifferentiableOn ℂ (fun s => A s z) (ball 0 ε) := by
    filter_upwards [hFae] with z hz
    exact bB_h0_deriv_holo (hUfirst z (subset_closure hz))
      (hUsecond z (subset_closure hz))
      (HarmonicFirstVariation.scalar_biparameter_local_bound
        (fun s hs t ht => hUb s t hs ht z (subset_closure hz))) 0 hzero
  obtain ⟨_, hDi, hD⟩ := finite_region_holomorphic_integral hε hAm hAholo hAb hzeroHalf
  obtain ⟨_, _, _, _, _, _, hmixed⟩ :=
    canonicalBiparameterKernel_mixed_inner_parameter_exchange R p hp Q (q k) (closure F) hcompact
  have hAderiv : (fun z : ℍ => deriv (fun s : ℂ => A s z) 0) =ᵐ[m]
      fun z => b z * ∫ ζ : ℍ,
        deriv (fun s : ℂ => deriv (fun t : ℂ => G s t z ζ) 0) 0 ∂flatArea := by
    filter_upwards [hFae] with z hz
    have heq : (fun s : ℂ => A s z) =ᶠ[𝓝 0]
        fun s : ℂ => b z * deriv (fun t : ℂ => P s t z) 0 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hε] with s hs
      have hd := ((hP z (subset_closure hz)).2.1 s hs).differentiableAt
        (isOpen_ball.mem_nhds hzero)
      exact (hd.hasDerivAt.const_mul (b z)).deriv
    exact (((hmixed z (subset_closure hz)).2.2.1.const_mul (b z)).congr_of_eventuallyEq heq).deriv
  have hOuter : Integrable (fun z : ℍ => b z * ∫ ζ : ℍ,
      deriv (fun s : ℂ => deriv (fun t : ℂ => G s t z ζ) 0) 0 ∂flatArea) m :=
    hDi.congr hAderiv
  have hfirstGerm : (fun s : ℂ => deriv (fun t : ℂ => X s t) 0) =ᶠ[𝓝 0]
      fun s => ∫ z : ℍ, A s z ∂m := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hε)] with s hs
    exact (hXd₂ s hs 0 hzeroHalf).2.2.deriv
  have hsecondD := hD.congr_of_eventuallyEq hfirstGerm
  have hscaledGerm : (fun s : ℂ => deriv (fun t : ℂ => c * X s t) 0) =ᶠ[𝓝 0]
      fun s => c * deriv (fun t : ℂ => X s t) 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hε)] with s hs
    have hd := (hXd₂ s hs 0 hzeroHalf).2.2
    rw [(hd.const_mul c).deriv, hd.deriv]
  have hscaledD := (hsecondD.const_mul c).congr_of_eventuallyEq hscaledGerm
  have hMetric : (fun s : ℂ => h j k (s • v)) =ᶠ[𝓝 0] fun s => c * X s (conj s) := by
    filter_upwards [nativeWeilPeterssonLocalCoefficient_line_mixed_integral
      R hp hg hgenus hΓ hfree hsmooth P₀ F hF j k v] with s hs
    calc
      h j k (s • v) = ∫ z in F, b z * ψ k (s • v) z ∂flatArea := hs.2
      _ = ∫ z : ℍ, b z * (c * P s (conj s) z) ∂m := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => congrArg (fun w : ℂ => b z * w) (hdiag s z))
      _ = c * X s (conj s) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => by dsimp only [U]; ring)
  have hMetricBar : (fun s => dzbar (fun u : ℂ => h j k (u • v)) s) =ᶠ[𝓝 0]
      fun s => dzbar (fun u => c * X u (conj u)) s := by
    filter_upwards [hMetric.fderiv (𝕜 := ℝ)] with s hs
    simp only [dzbar, hs]
  refine ⟨ε / 2, M, half_pos hε, hM, ?_, hOuter, ?_⟩
  · intro s hs t ht
    exact ⟨hUi s t (ball_subset_ball hhalf hs) (ball_subset_ball hhalf ht),
      hUb s t (ball_subset_ball hhalf hs) (ball_subset_ball hhalf ht)⟩
  · calc
      dz (fun s : ℂ => dzbar (fun u : ℂ => h j k (u • v)) s) 0 =
          dz (fun s => dzbar (fun u => c * X u (conj u)) s) 0 := by
        simp only [dz, hMetricBar.fderiv_eq]
      _ = deriv (fun s : ℂ => deriv (fun t : ℂ => c * X s t) 0) 0 := hphysical
      _ = c * ∫ z : ℍ, deriv (fun s : ℂ => A s z) 0 ∂m := hscaledD.deriv
      _ = _ := by rw [integral_congr_ae hAderiv]

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
