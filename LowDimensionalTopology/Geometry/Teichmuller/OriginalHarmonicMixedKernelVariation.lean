module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPassiveKernelVariation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPassiveKernelCurves
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInnerPrincipalValue

/-!
# The actual mixed kernel and its three ordered terms

An independently existing scalar mixed derivative is identified through
countable almost-everywhere L2 coherence. The two radial principal values
retain their stated order, and the cross correction is genuinely ordinary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter MeasureTheory Topology Metric
open scoped ComplexConjugate UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces GammaMeasurableBeltrami LiZhongQC

universe w
variable {Y : Type w} [TopologicalSpace Y] (S : ClosedRiemannSurface Y) (pS : ℍ → Y)

open WeilPetersson

theorem actual_cross_kernel_separately_holomorphic
    {Γ : Subgroup Deck}
    (hp : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Γ pS)
    (q : HolomorphicQuadraticDifferential S.toRiemannAtlas) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z x : ℍ,
      let K := fun s t : ℂ =>
        dz (canonicalBiparameterFamily S pS q s t) x *
          dz (canonicalBiparameterFamily S pS q s t) (conj (z : ℂ)) /
          (canonicalBiparameterFamily S pS q s t x -
            canonicalBiparameterFamily S pS q s t (conj (z : ℂ))) ^ 2
      (∀ t ∈ ball (0 : ℂ) ε, DifferentiableOn ℂ (fun s => K s t) (ball 0 ε)) ∧
      (∀ s ∈ ball (0 : ℂ) ε, DifferentiableOn ℂ (K s) (ball 0 ε)) := by
  obtain ⟨εP, hεP, _, hdzfirst, hdzsecond, _⟩ :=
    canonicalBiparameterFamily_first_spatial_parameter_control S pS hp q
  obtain ⟨εV, hεV, hspec, hfirst, hsecond⟩ :=
    canonicalBiparameterFamily_separately_holomorphic S pS hp q
  let ε := min εP εV
  have hε : 0 < ε := lt_min hεP hεV
  have heP : ε ≤ εP := min_le_left _ _
  have heV : ε ≤ εV := min_le_right _ _
  refine ⟨ε, hε, ?_⟩
  intro z x
  dsimp only
  have hx : (x : ℂ) ∈ upperHalf ∪ lowerHalf := Or.inl x.im_pos
  have hz : conj (z : ℂ) ∈ upperHalf ∪ lowerHalf := by
    right
    change (conj (z : ℂ)).im < 0
    simpa only [conj_im, UpperHalfPlane.coe_im] using neg_lt_zero.mpr z.im_pos
  have hne : (x : ℂ) ≠ conj (z : ℂ) := by
    intro he
    have hi := congrArg Complex.im he
    simp only [conj_im, UpperHalfPlane.coe_im] at hi
    linarith [x.im_pos, z.im_pos]
  have hden (s t : ℂ) (hs : s ∈ ball (0 : ℂ) ε) (ht : t ∈ ball (0 : ℂ) ε) :
      canonicalBiparameterFamily S pS q s t x -
        canonicalBiparameterFamily S pS q s t (conj (z : ℂ)) ≠ 0 := by
    obtain ⟨κ, hκ⟩ := (hspec s t ((mem_ball_zero_iff.mp hs).trans_le heV)
      ((mem_ball_zero_iff.mp ht).trans_le heV)).2.1
    exact sub_ne_zero.mpr (fun he => hne (hκ.2.2.1.2.1 (mem_univ _) (mem_univ _) he))
  constructor
  · intro t ht
    have hxt := ((hdzfirst t ((mem_ball_zero_iff.mp ht).trans_le heP) x hx).1).mono
      (ball_subset_ball heP)
    have hzt := ((hdzfirst t ((mem_ball_zero_iff.mp ht).trans_le heP)
      (conj (z : ℂ)) hz).1).mono (ball_subset_ball heP)
    have hvx := (hfirst t ((mem_ball_zero_iff.mp ht).trans_le heV) (x : ℂ)).mono
      (ball_subset_ball heV)
    have hvz := (hfirst t ((mem_ball_zero_iff.mp ht).trans_le heV) (conj (z : ℂ))).mono
      (ball_subset_ball heV)
    exact (hxt.fun_mul hzt).fun_div ((hvx.fun_sub hvz).fun_pow 2)
      (fun s hs => pow_ne_zero 2 (hden s t hs ht))
  · intro s hs
    have hxs := ((hdzsecond s ((mem_ball_zero_iff.mp hs).trans_le heP) x hx).1).mono
      (ball_subset_ball heP)
    have hzs := ((hdzsecond s ((mem_ball_zero_iff.mp hs).trans_le heP)
      (conj (z : ℂ)) hz).1).mono (ball_subset_ball heP)
    have hvx := (hsecond s ((mem_ball_zero_iff.mp hs).trans_le heV) (x : ℂ)).mono
      (ball_subset_ball heV)
    have hvz := (hsecond s ((mem_ball_zero_iff.mp hs).trans_le heV) (conj (z : ℂ))).mono
      (ball_subset_ball heV)
    exact (hxs.fun_mul hzs).fun_div ((hvx.fun_sub hvz).fun_pow 2)
      (fun t ht => pow_ne_zero 2 (hden s t hs ht))

theorem actual_cross_kernel_uniform_scalar_bound
    {Γ : Subgroup Deck}
    (hp : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Γ pS)
    (q : HolomorphicQuadraticDifferential S.toRiemannAtlas) (z x : ℍ) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 ≤ M ∧ ∀ s t : ℂ, ‖s‖ < ε → ‖t‖ < ε →
      ‖dz (canonicalBiparameterFamily S pS q s t) x *
          dz (canonicalBiparameterFamily S pS q s t) (conj (z : ℂ)) /
          (canonicalBiparameterFamily S pS q s t x -
            canonicalBiparameterFamily S pS q s t (conj (z : ℂ))) ^ 2‖ ≤ M := by
  let C : Set ℍ := {x} ∪ {z}
  have hC : IsCompact C := isCompact_singleton.union isCompact_singleton
  have hxC : x ∈ C := Or.inl (mem_singleton x)
  have hzC : z ∈ C := Or.inr (mem_singleton z)
  obtain ⟨εG, d, _, hεG, hd, _, himage⟩ :=
    canonicalBiparameterFamily_compact_image_control S pS hp q C hC
  obtain ⟨εS, hεS, hC1, hreflect, _, hcompact⟩ :=
    canonicalBiparameterFamily_spatial_c1_compact_control S pS hp q
  obtain ⟨δ, D, hδ, hδS, hD, hbound⟩ := hcompact C hC
  refine ⟨min εG δ, D ^ 2 / d ^ 2, lt_min hεG hδ, by positivity, ?_⟩
  intro s t hs ht
  have hsG : ‖s‖ < εG := hs.trans_le (min_le_left _ _)
  have htG : ‖t‖ < εG := ht.trans_le (min_le_left _ _)
  have hsδ : ‖s‖ < δ := hs.trans_le (min_le_right _ _)
  have htδ : ‖t‖ < δ := ht.trans_le (min_le_right _ _)
  let F := canonicalBiparameterFamily S pS q s t
  let G := canonicalBiparameterFamily S pS q (conj t) (conj s)
  let a : ℂ := conj (z : ℂ)
  have hGdiff : DifferentiableAt ℝ G (conj a) := by
    have h := (hC1 (conj t) (conj s)
      (by simpa only [norm_conj] using htδ.trans_le hδS)
      (by simpa only [norm_conj] using hsδ.trans_le hδS)).differentiableOn_one.differentiableAt
        ((isOpen_upperHalf.union isOpen_lowerHalf).mem_nhds (Or.inl z.im_pos))
    simpa only [a, Complex.conj_conj] using h
  have hFa : dz F a = conj (dz G (z : ℂ)) := by
    have he : F = fun w : ℂ => conj (G (conj w)) :=
      hreflect s t (hsδ.trans_le hδS) (htδ.trans_le hδS)
    rw [he]
    simpa only [a, Complex.conj_conj] using (abR_x_dz_dzbar_conj hGdiff).2.1
  have hxD : ‖dz F x‖ ≤ D :=
    (norm_dz_le_real_derivative F x).trans (hbound s t hsδ htδ x hxC)
  have haD : ‖dz F a‖ ≤ D := by
    rw [hFa, norm_conj]
    exact (norm_dz_le_real_derivative G z).trans
      (hbound (conj t) (conj s) (by simpa only [norm_conj] using htδ)
        (by simpa only [norm_conj] using hsδ) z hzC)
  have haL : a.im ≤ 0 := by
    simpa only [a, conj_im, UpperHalfPlane.coe_im] using neg_nonpos.mpr z.im_pos.le
  have hsep : d ≤ ‖F x - F a‖ := ((himage s t hsG htG).2 x hxC).2.1 a haL
  change ‖dz F x * dz F a / (F x - F a) ^ 2‖ ≤ D ^ 2 / d ^ 2
  rw [norm_div, norm_mul, norm_pow]
  apply div_le_div₀ (sq_nonneg D) ?_ (sq_pos_of_pos hd)
    (pow_le_pow_left₀ hd.le hsep 2)
  exact (mul_le_mul hxD haD (norm_nonneg _) hD).trans_eq (pow_two D).symm

private theorem actual_cross_kernel_active_derivative_hasDerivAt
    {Γ : Subgroup Deck}
    (hp : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Γ pS)
    (q : HolomorphicQuadraticDifferential S.toRiemannAtlas) (z x : ℍ) :
    let K := fun s t : ℂ =>
      dz (canonicalBiparameterFamily S pS q s t) x *
        dz (canonicalBiparameterFamily S pS q s t) (conj (z : ℂ)) /
        (canonicalBiparameterFamily S pS q s t x -
          canonicalBiparameterFamily S pS q s t (conj (z : ℂ))) ^ 2
    HasDerivAt (fun t : ℂ => deriv (fun s : ℂ => K s t) 0)
      (deriv (fun t : ℂ => deriv (fun s : ℂ => K s t) 0) 0) 0 := by
  dsimp only
  obtain ⟨εH, hεH, hhol⟩ := actual_cross_kernel_separately_holomorphic S pS hp q
  obtain ⟨εB, M, hεB, _, hbound⟩ := actual_cross_kernel_uniform_scalar_bound S pS hp q z x
  let K := fun s t : ℂ =>
    dz (canonicalBiparameterFamily S pS q s t) x *
      dz (canonicalBiparameterFamily S pS q s t) (conj (z : ℂ)) /
      (canonicalBiparameterFamily S pS q s t x -
        canonicalBiparameterFamily S pS q s t (conj (z : ℂ))) ^ 2
  let ε := min εH εB
  have hε : 0 < ε := lt_min hεH hεB
  have hfirst (t : ℂ) (ht : t ∈ ball (0 : ℂ) ε) :
      DifferentiableOn ℂ (fun s => K s t) (ball 0 ε) :=
    ((hhol z x).1 t (ball_subset_ball (min_le_left _ _) ht)).mono
      (ball_subset_ball (min_le_left _ _))
  have hsecond (s : ℂ) (hs : s ∈ ball (0 : ℂ) ε) :
      DifferentiableOn ℂ (K s) (ball 0 ε) :=
    ((hhol z x).2 s (ball_subset_ball (min_le_left _ _) hs)).mono
      (ball_subset_ball (min_le_left _ _))
  have hb (s t : ℂ) (hs : s ∈ ball (0 : ℂ) ε) (ht : t ∈ ball (0 : ℂ) ε) :
      ‖K s t‖ ≤ M := hbound s t
    ((mem_ball_zero_iff.mp hs).trans_le (min_le_right _ _))
    ((mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _))
  have hlocal : ∀ t₀ ∈ ball (0 : ℂ) ε, ∀ s₀ ∈ ball (0 : ℂ) ε,
      ∃ r > 0, ball t₀ r ⊆ ball (0 : ℂ) ε ∧ ball s₀ r ⊆ ball (0 : ℂ) ε ∧
        ∃ B : ℝ, ∀ t ∈ ball t₀ r, ∀ s ∈ ball s₀ r, ‖K s t‖ ≤ B := by
    intro t₀ ht₀ s₀ hs₀
    obtain ⟨b, hb0, hbP⟩ := Metric.isOpen_iff.mp isOpen_ball t₀ ht₀
    obtain ⟨c, hc0, hcP⟩ := Metric.isOpen_iff.mp isOpen_ball s₀ hs₀
    refine ⟨min b c, lt_min hb0 hc0,
      (ball_subset_ball (min_le_left _ _)).trans hbP,
      (ball_subset_ball (min_le_right _ _)).trans hcP, M, ?_⟩
    intro t ht s hs
    exact hb s t (hcP (ball_subset_ball (min_le_right _ _) hs))
      (hbP (ball_subset_ball (min_le_left _ _) ht))
  have hd := bB_h0_deriv_holo (F := fun t s : ℂ => K s t)
    hsecond hfirst hlocal 0 (mem_ball_self hε)
  exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))).hasDerivAt

private theorem actual_passive_full_input_hilbert_ae
    {Γ : Subgroup Deck}
    (hp : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Γ pS)
    (q : HolomorphicQuadraticDifferential S.toRiemannAtlas) (z : ℍ) :
    let K := fun (t : ℂ) (η : ℍ) =>
      dz (canonicalBiparameterFamily S pS q 0 t) η *
        dz (canonicalBiparameterFamily S pS q 0 t) (conj (z : ℂ)) /
        (canonicalBiparameterFamily S pS q 0 t η -
          canonicalBiparameterFamily S pS q 0 t (conj (z : ℂ))) ^ 2
    let W := fun t => SourceKernel.upperExtension (fun η => harmonicPlane S pS q η * K t η)
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, ‖t‖ < ε →
      hilbertH (W t) =ᵐ[(volume : Measure ℂ).restrict upperHalf]
        fun y : ℂ => dz (canonicalBiparameterFamily S pS q 0 t) (conj (z : ℂ)) *
          hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q z t) y := by
  dsimp only
  obtain ⟨εL, _, hεL, _, hLp⟩ :=
    canonicalPassiveWeightedKernelInput_uniform_memLp_two S pS hp q z
  obtain ⟨εH, hεH, hHSmooth⟩ := actual_passive_weighted_input_radial_eq_hilbert_ae S pS hp q z
  refine ⟨min εL εH, lt_min hεL hεH, ?_⟩
  intro t ht
  let f := canonicalPassiveWeightedKernelInput S pS q z t
  let c := dz (canonicalBiparameterFamily S pS q 0 t) (conj (z : ℂ))
  let W := SourceKernel.upperExtension (fun η : ℍ => harmonicPlane S pS q η *
    (dz (canonicalBiparameterFamily S pS q 0 t) η * c /
      (canonicalBiparameterFamily S pS q 0 t η -
        canonicalBiparameterFamily S pS q 0 t (conj (z : ℂ))) ^ 2))
  have hfactor : W = c • f := by
    funext y
    by_cases hy : 0 < y.im
    · simp only [W, f, canonicalPassiveWeightedKernelInput, SourceKernel.upperExtension,
        hy, dite_true, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [W, f, canonicalPassiveWeightedKernelInput, SourceKernel.upperExtension,
        hy, dite_false, Pi.smul_apply, smul_eq_mul, mul_zero]
  have hscale : hilbertH W =ᵐ[(volume : Measure ℂ)] fun y : ℂ => c * hilbertH f y := by
    rw [hfactor]
    have hf : MemLp f 2 (volume : Measure ℂ) :=
      (hLp t (ht.trans_le (min_le_left _ _))).1
    filter_upwards [hilbertH_smul_ae (ω := f) c hf] with y hy
    simpa only [Pi.smul_apply, smul_eq_mul] using hy
  filter_upwards [ae_restrict_of_ae hscale,
    hHSmooth t (ht.trans_le (min_le_right _ _))] with y h₁ h₂
  exact h₁.trans (congrArg (fun w : ℂ => c * w) h₂.symm)

/-- The actual mixed kernel derivative is the Hilbert transform of the actual
L2 input derivative plus the ordinary reflected cross-kernel correction.
The identity holds almost everywhere on the original upper half-plane.
Its scalar mixed derivative exists independently of the Lp representatives. -/
theorem canonicalBiparameterKernel_mixed_hilbert_correction_of_commutator
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    {Γ : Subgroup Deck}
    (hp : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Γ pS)
    (q : HolomorphicQuadraticDifferential S.toRiemannAtlas) (z : ℍ) :
    let K := fun (s t : ℂ) (η : ℍ) =>
      dz (canonicalBiparameterFamily S pS q s t) η *
        dz (canonicalBiparameterFamily S pS q s t) (conj (z : ℂ)) /
        (canonicalBiparameterFamily S pS q s t η -
          canonicalBiparameterFamily S pS q s t (conj (z : ℂ))) ^ 2
    let W := fun t => SourceKernel.upperExtension (fun η => harmonicPlane S pS q η * K 0 t η)
    let B₁ := fun x : ℍ => upperHalf.indicator (fun η : ℂ =>
      -(1 / Real.pi : ℂ) * ∫ w : ℂ in upperHalf,
        conj (harmonicPlane S pS q w) / ((conj w - x) ^ 2 * (conj w - η) ^ 2))
    ∃ (J : ℂ → ℂ) (_hJ : MemLp J 2 (volume : Measure ℂ)),
      Measurable J ∧
      (∀ᵐ η : ℂ,
        HasDerivAt (fun t => W t η) (J η) 0 ∧
        J η = SourceKernel.upperExtension
          (fun ξ => harmonicPlane S pS q ξ * deriv (fun t => K 0 t ξ) 0) η) ∧
      ∀ᵐ x : ℍ ∂flatArea,
        Integrable (fun η : ℂ => W 0 η * B₁ x η) volume ∧
        HasDerivAt (fun t : ℂ => deriv (fun s : ℂ => K s t x) 0)
          (hilbertH J x - (1 / Real.pi : ℂ) * ∫ η : ℂ, W 0 η * B₁ x η) 0 := by
  dsimp only
  let K := fun (s t : ℂ) (η : ℍ) =>
    dz (canonicalBiparameterFamily S pS q s t) η *
      dz (canonicalBiparameterFamily S pS q s t) (conj (z : ℂ)) /
      (canonicalBiparameterFamily S pS q s t η -
        canonicalBiparameterFamily S pS q s t (conj (z : ℂ))) ^ 2
  let W := fun t => SourceKernel.upperExtension (fun η => harmonicPlane S pS q η * K 0 t η)
  let f := canonicalPassiveWeightedKernelInput S pS q z
  let c := fun t : ℂ => dz (canonicalBiparameterFamily S pS q 0 t) (conj (z : ℂ))
  let B₁ := fun x : ℍ => upperHalf.indicator (fun η : ℂ =>
    -(1 / Real.pi : ℂ) * ∫ w : ℂ in upperHalf,
      conj (harmonicPlane S pS q w) / ((conj w - x) ^ 2 * (conj w - η) ^ 2))
  obtain ⟨J, hJ, τ, hJm, hcanonical, hτne, hτlim, hHlim⟩ :=
    actual_passive_hilbert_difference_quotient_ae_subsequence S pS hp q z
  obtain ⟨εH, hεH, hHvalue⟩ := actual_passive_full_input_hilbert_ae S pS hp q z
  have hHn (n : ℕ) : ∀ᵐ y : ℂ ∂(volume : Measure ℂ).restrict upperHalf,
      ‖τ n‖ < εH → hilbertH (W (τ n)) y = c (τ n) * hilbertHSmooth (f (τ n)) y := by
    by_cases hn : ‖τ n‖ < εH
    · exact (hHvalue (τ n) hn).mono (fun _ he _ => he)
    · exact Eventually.of_forall (fun _ h => False.elim (hn h))
  have h0H : ‖(0 : ℂ)‖ < εH := by simpa only [norm_zero] using hεH
  have hcore : ∀ᵐ y : ℂ ∂(volume : Measure ℂ).restrict upperHalf,
      Tendsto (fun n => (hilbertH (W (τ n)) y - hilbertH (W 0) y) / τ n)
        atTop (𝓝 (hilbertH J y)) ∧
      (∀ n, ‖τ n‖ < εH → hilbertH (W (τ n)) y =
        c (τ n) * hilbertHSmooth (f (τ n)) y) ∧
      hilbertH (W 0) y = c 0 * hilbertHSmooth (f 0) y := by
    filter_upwards [ae_restrict_of_ae hHlim, ae_all_iff.mpr hHn,
      hHvalue 0 h0H] with y h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  rw [← map_flat_coe, UpperHalfPlane.measurableEmbedding_coe.ae_map_iff] at hcore
  refine ⟨J, hJ, hJm, hcanonical, ?_⟩
  filter_upwards [hcore] with x hx
  obtain ⟨εA, hεA, hA⟩ :=
    canonicalBiparameterKernel_active_first_variation_of_commutator S pS hcomm hp q z x
  obtain ⟨_, _, _, _, hPi, hPd⟩ :=
    actual_passive_regular_pairing_cross_kernel_derivative S pS hp q z x
  let R := canonicalPassiveRegularKernelInput S pS q x
  let I : ℂ → ℂ := fun t => ∫ η : ℂ, W t η * R t η
  let L : ℂ → ℂ := fun t => deriv (fun s : ℂ => K s t x) 0
  let Q : ℂ := ∫ η : ℂ, W 0 η * B₁ x η
  have hL : HasDerivAt L (deriv L 0) 0 :=
    actual_cross_kernel_active_derivative_hasDerivAt S pS hp q z x
  have hI : HasDerivAt I Q 0 := hPd
  have hτlim' : Tendsto τ atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτlim, Eventually.of_forall hτne⟩
  have hLslope : Tendsto (fun n => (L (τ n) - L 0) / τ n) atTop (𝓝 (deriv L 0)) := by
    simpa only [Function.comp_def, zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hL.tendsto_slope_zero.comp hτlim'
  have hIslope : Tendsto (fun n => (I (τ n) - I 0) / τ n) atTop (𝓝 Q) := by
    simpa only [Function.comp_def, zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hI.tendsto_slope_zero.comp hτlim'
  have hfactor (t η : ℂ) : W t η = c t * f t η := by
    by_cases hη : 0 < η.im
    · simp only [W, f, c, K, canonicalPassiveWeightedKernelInput, SourceKernel.upperExtension,
        hη, dite_true]
      ring
    · simp only [W, f, canonicalPassiveWeightedKernelInput, SourceKernel.upperExtension,
        hη, dite_false, mul_zero]
  have hIscale (t : ℂ) : c t * (∫ η : ℂ, f t η * R t η) = I t := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (fun η => by
      change c t * (f t η * R t η) = W t η * R t η
      rw [hfactor t η]
      ring))
  have hLeq (t : ℂ) (htA : ‖t‖ < εA)
      (htH : hilbertH (W t) x = c t * hilbertHSmooth (f t) x) :
      L t = hilbertH (W t) x - (1 / Real.pi : ℂ) * I t := by
    have hd := (hA t htA).2.2.deriv
    change L t = c t * (hilbertHSmooth (f t) x -
      (1 / Real.pi : ℂ) * ∫ η : ℂ, f t η * R t η) at hd
    rw [hd, htH, ← hIscale t]
    ring
  have hL0 : L 0 = hilbertH (W 0) x - (1 / Real.pi : ℂ) * I 0 :=
    hLeq 0 (by simpa only [norm_zero] using hεA) hx.2.2
  have hseq : (fun n => (L (τ n) - L 0) / τ n) =ᶠ[atTop]
      fun n => (hilbertH (W (τ n)) x - hilbertH (W 0) x) / τ n -
        (1 / Real.pi : ℂ) * ((I (τ n) - I 0) / τ n) := by
    filter_upwards [hτlim.eventually (ball_mem_nhds (0 : ℂ) (lt_min hεA hεH))] with n hn
    have hn' : ‖τ n‖ < min εA εH := mem_ball_zero_iff.mp hn
    rw [hLeq (τ n) (hn'.trans_le (min_le_left _ _))
      (hx.2.1 n (hn'.trans_le (min_le_right _ _))), hL0]
    ring
  have hright := hx.1.sub (hIslope.const_mul (1 / Real.pi : ℂ))
  have hD : deriv L 0 = hilbertH J x - (1 / Real.pi : ℂ) * Q :=
    tendsto_nhds_unique hLslope (hright.congr' hseq.symm)
  exact ⟨hPi, hL.congr_deriv hD⟩

private theorem actual_cross_kernel_passive_first_at_zero
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    {Γ : Subgroup Deck}
    (hp : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Γ pS)
    (q : HolomorphicQuadraticDifferential S.toRiemannAtlas) (z x : ℍ) :
    HasDerivAt (fun t : ℂ =>
      dz (canonicalBiparameterFamily S pS q 0 t) x *
        dz (canonicalBiparameterFamily S pS q 0 t) (conj (z : ℂ)) /
        (canonicalBiparameterFamily S pS q 0 t x -
          canonicalBiparameterFamily S pS q 0 t (conj (z : ℂ))) ^ 2)
      (conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q x 0) z)) 0 := by
  obtain ⟨εA, hεA, hA⟩ :=
    canonicalBiparameterKernel_active_first_variation_of_commutator S pS hcomm hp q x z
  have hF0 : canonicalBiparameterFamily S pS q 0 0 = id := by
    simpa only [map_zero] using
      (canonicalBiparameterFamily_diagonal S pS q 0).trans (canonicalFamily_zero S pS q)
  have hdz0 : dz (id : ℂ → ℂ) = fun _ => 1 := by
    funext y
    simp only [dz, fderiv_id, ContinuousLinearMap.id_apply]
    rw [I_mul_I]
    ring
  have hR0 : canonicalPassiveRegularKernelInput S pS q z 0 = 0 := by
    funext y
    by_cases hy : y ∈ upperHalf
    · simp only [canonicalPassiveRegularKernelInput, indicator_of_mem hy, hF0, hdz0,
        id_eq, one_mul, sub_self, Pi.zero_apply]
    · simp only [canonicalPassiveRegularKernelInput, indicator_of_notMem hy, Pi.zero_apply]
  have hactive : HasDerivAt (fun s : ℂ =>
      dz (canonicalBiparameterFamily S pS q s 0) z *
        dz (canonicalBiparameterFamily S pS q s 0) (conj (x : ℂ)) /
        (canonicalBiparameterFamily S pS q s 0 z -
          canonicalBiparameterFamily S pS q s 0 (conj (x : ℂ))) ^ 2)
      (hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q x 0) z) 0 := by
    simpa only [hF0, hdz0, hR0, Pi.zero_apply, mul_zero, integral_zero, sub_zero, one_mul] using
      (hA 0 (by simpa only [norm_zero] using hεA)).2.2
  obtain ⟨ε, hε, hC1, hreflect, _, _⟩ :=
    canonicalBiparameterFamily_spatial_c1_compact_control S pS hp q
  have heq : (fun t : ℂ =>
      dz (canonicalBiparameterFamily S pS q 0 t) x *
        dz (canonicalBiparameterFamily S pS q 0 t) (conj (z : ℂ)) /
        (canonicalBiparameterFamily S pS q 0 t x -
          canonicalBiparameterFamily S pS q 0 t (conj (z : ℂ))) ^ 2) =ᶠ[𝓝 0]
      fun t : ℂ => conj
        (dz (canonicalBiparameterFamily S pS q (conj t) 0) z *
          dz (canonicalBiparameterFamily S pS q (conj t) 0) (conj (x : ℂ)) /
          (canonicalBiparameterFamily S pS q (conj t) 0 z -
            canonicalBiparameterFamily S pS q (conj t) 0 (conj (x : ℂ))) ^ 2) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hε] with t ht
    let F := canonicalBiparameterFamily S pS q 0 t
    let G := canonicalBiparameterFamily S pS q (conj t) 0
    have hct : ‖conj t‖ < ε := by simpa only [norm_conj] using mem_ball_zero_iff.mp ht
    have h0 : ‖(0 : ℂ)‖ < ε := by simpa only [norm_zero] using hε
    have hGx : DifferentiableAt ℝ G (conj (x : ℂ)) :=
      (hC1 (conj t) 0 hct h0).differentiableOn_one.differentiableAt
        ((isOpen_upperHalf.union isOpen_lowerHalf).mem_nhds (Or.inr (by
          change (conj (x : ℂ)).im < 0
          simpa only [conj_im, UpperHalfPlane.coe_im] using neg_lt_zero.mpr x.im_pos)))
    have hGz : DifferentiableAt ℝ G (conj (conj (z : ℂ))) := by
      simpa only [Complex.conj_conj] using
        (hC1 (conj t) 0 hct h0).differentiableOn_one.differentiableAt
          ((isOpen_upperHalf.union isOpen_lowerHalf).mem_nhds (Or.inl z.im_pos))
    have hr : F = fun y : ℂ => conj (G (conj y)) := by
      simpa only [F, G, map_zero] using hreflect 0 t h0 (mem_ball_zero_iff.mp ht)
    have hJx : dz F x = conj (dz G (conj (x : ℂ))) := by
      rw [hr]
      exact (abR_x_dz_dzbar_conj hGx).2.1
    have hJz : dz F (conj (z : ℂ)) = conj (dz G z) := by
      rw [hr]
      simpa only [Complex.conj_conj] using (abR_x_dz_dzbar_conj hGz).2.1
    change dz F x * dz F (conj (z : ℂ)) / (F x - F (conj (z : ℂ))) ^ 2 =
      conj (dz G z * dz G (conj (x : ℂ)) / (G z - G (conj (x : ℂ))) ^ 2)
    rw [hJx, hJz, hr]
    simp only [Complex.conj_conj, map_div₀, map_mul, map_pow, map_sub]
    rw [show (conj (G (conj (x : ℂ))) - conj (G z)) ^ 2 =
      (conj (G z) - conj (G (conj (x : ℂ)))) ^ 2 by ring]
    ring
  have h := hactive.conj_conj
  have h' : HasDerivAt (fun t : ℂ => conj
      (dz (canonicalBiparameterFamily S pS q (conj t) 0) z *
        dz (canonicalBiparameterFamily S pS q (conj t) 0) (conj (x : ℂ)) /
        (canonicalBiparameterFamily S pS q (conj t) 0 z -
          canonicalBiparameterFamily S pS q (conj t) 0 (conj (x : ℂ))) ^ 2))
      (conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q x 0) z)) 0 := by
    simpa only [Function.comp_def, map_zero] using h
  exact h'.congr_of_eventuallyEq heq

/-- The inner lower principal value is taken first. Its reflected upper
radial representative is the actual derivative of the passive kernel.
The resulting outer input belongs to planar L2 and feeds the actual mixed
kernel derivative almost everywhere on the original upper half-plane. -/
theorem canonicalBiparameterKernel_mixed_reflected_inner_of_commutator
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    {Γ : Subgroup Deck}
    (hp : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Γ pS)
    (q : HolomorphicQuadraticDifferential S.toRiemannAtlas) (z : ℍ) :
    let K := fun (s t : ℂ) (η : ℍ) =>
      dz (canonicalBiparameterFamily S pS q s t) η *
        dz (canonicalBiparameterFamily S pS q s t) (conj (z : ℂ)) /
        (canonicalBiparameterFamily S pS q s t η -
          canonicalBiparameterFamily S pS q s t (conj (z : ℂ))) ^ 2
    let W := fun t => SourceKernel.upperExtension (fun η => harmonicPlane S pS q η * K 0 t η)
    let B₁ := fun x : ℍ => upperHalf.indicator (fun η : ℂ =>
      -(1 / Real.pi : ℂ) * ∫ w : ℂ in upperHalf,
        conj (harmonicPlane S pS q w) / ((conj w - x) ^ 2 * (conj w - η) ^ 2))
    let J₂ := SourceKernel.upperExtension (fun η => harmonicPlane S pS q η *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q η 0) z))
    MemLp J₂ 2 (volume : Measure ℂ) ∧
      ∀ᵐ x : ℍ ∂flatArea,
        Integrable (fun η : ℂ => W 0 η * B₁ x η) volume ∧
        HasDerivAt (fun t : ℂ => deriv (fun s : ℂ => K s t x) 0)
          (hilbertH J₂ x - (1 / Real.pi : ℂ) * ∫ η : ℂ, W 0 η * B₁ x η) 0 := by
  dsimp only
  obtain ⟨J, hJ, _, hcanonical, hC⟩ :=
    canonicalBiparameterKernel_mixed_hilbert_correction_of_commutator S pS hcomm hp q z
  let J₂ := SourceKernel.upperExtension (fun η : ℍ => harmonicPlane S pS q η *
    conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q η 0) z))
  have hJJ₂ : J =ᵐ[(volume : Measure ℂ)] J₂ := by
    filter_upwards [hcanonical] with η hη
    rw [hη.2]
    by_cases hηU : 0 < η.im
    · have hd := (actual_cross_kernel_passive_first_at_zero S pS hcomm hp q z
        (⟨η, hηU⟩ : ℍ)).deriv
      simp only [J₂, SourceKernel.upperExtension, hηU, dite_true]
      rw [hd]
    · simp only [J₂, SourceKernel.upperExtension, hηU, dite_false]
  have hH := hilbertH_congr_ae hJJ₂
  refine ⟨(memLp_congr_ae hJJ₂).mp hJ, ?_⟩
  filter_upwards [hC] with x hx
  exact ⟨hx.1, hx.2.congr_deriv (by rw [congrFun hH (x : ℂ)])⟩

private theorem actual_passive_cross_derivative_holomorphic
    {Γ : Subgroup Deck}
    (hp : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Γ pS)
    (q : HolomorphicQuadraticDifferential S.toRiemannAtlas) (z : ℍ) :
    DifferentiableOn ℂ (fun y : ℂ => deriv (fun t : ℂ =>
      dz (canonicalBiparameterFamily S pS q 0 t) y *
        dz (canonicalBiparameterFamily S pS q 0 t) (conj (z : ℂ)) /
        (canonicalBiparameterFamily S pS q 0 t y -
          canonicalBiparameterFamily S pS q 0 t (conj (z : ℂ))) ^ 2) 0) upperHalf := by
  let a : ℂ := conj (z : ℂ)
  let F := fun t : ℂ => canonicalBiparameterFamily S pS q 0 t
  let V : ℂ → ℂ := fun y =>
    conj (normalizedCauchyTOn upperHalf (harmonicPlane S pS q) (conj y))
  let c : ℂ → ℂ := fun t => dz (F t) a
  let Ψ : ℂ → ℂ := fun y => deriv (fun t : ℂ =>
    dz (F t) y * c t / (F t y - F t a) ^ 2) 0
  have ha : a ∈ lowerHalf := by
    change a.im < 0
    simpa only [a, conj_im, UpperHalfPlane.coe_im] using neg_lt_zero.mpr z.im_pos
  obtain ⟨εP, hεP, _, _, hparam, _⟩ :=
    canonicalBiparameterFamily_first_spatial_parameter_control S pS hp q
  have hc : HasDerivAt c (deriv c 0) 0 :=
    (((hparam 0 (by simpa only [norm_zero] using hεP) a (Or.inr ha)).1).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hεP))).hasDerivAt
  obtain ⟨εF, hεF, hdata⟩ := actual_passive_conformal_data S pS hp q
  have hF0 : F 0 = id := by
    simpa only [F, map_zero] using
      (canonicalBiparameterFamily_diagonal S pS q 0).trans (canonicalFamily_zero S pS q)
  have hdz0 : dz (id : ℂ → ℂ) = fun _ => 1 := by
    funext y
    simp only [dz, fderiv_id, ContinuousLinearMap.id_apply]
    rw [I_mul_I]
    ring
  have hc0 : c 0 = 1 := by simp only [c, hF0, hdz0]
  have hne (y : ℂ) (hy : y ∈ upperHalf) : y - a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hi := congrArg Complex.im he
    simp only [a, conj_im, UpperHalfPlane.coe_im] at hi
    linarith [show 0 < y.im from hy, z.im_pos]
  have hEq (y : ℂ) (hy : y ∈ upperHalf) :
      Ψ y = (deriv V y + deriv c 0) / (y - a) ^ 2 -
        2 * (V y - V a) / (y - a) ^ 3 := by
    have heq : (fun t : ℂ => dz (F t) y) =ᶠ[𝓝 0] fun t => deriv (F t) y := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hεF] with t ht
      exact dz_eq_deriv
        ((hdata t ht).2.differentiableAt (isOpen_upperHalf.mem_nhds hy))
    have hD : HasDerivAt (fun t : ℂ => dz (F t) y) (deriv V y) 0 :=
      (actual_passive_deriv_first_variation S pS hp q (⟨y, hy⟩ : ℍ)).congr_of_eventuallyEq heq
    have hsub : HasDerivAt (fun t : ℂ => F t y - F t a) (V y - V a) 0 :=
      (actual_passive_point_first_variation S pS hp q y).fun_sub
        (actual_passive_point_first_variation S pS hp q a)
    have hden : HasDerivAt (fun t : ℂ => (F t y - F t a) ^ 2)
        (2 * (y - a) * (V y - V a)) 0 := by
      simpa only [hF0, id_eq, Nat.reduceSub, pow_one] using! hsub.fun_pow 2
    have h := (hD.fun_mul hc).fun_div hden
      (by simpa only [hF0, id_eq] using pow_ne_zero 2 (hne y hy))
    have h' : HasDerivAt (fun t : ℂ => dz (F t) y * c t / (F t y - F t a) ^ 2)
        ((deriv V y + deriv c 0) / (y - a) ^ 2 -
          2 * (V y - V a) / (y - a) ^ 3) 0 := by
      apply h.congr_deriv
      simp only [hF0, hdz0, hc0, one_mul, mul_one]
      change ((deriv V y + deriv c 0) * (y - a) ^ 2 -
          2 * (y - a) * (V y - V a)) / ((y - a) ^ 2) ^ 2 = _
      field_simp [hne y hy]
    exact h'.deriv
  have hV : DifferentiableOn ℂ V upperHalf := actual_passive_base_variation_holomorphic S pS hp q
  have hden : DifferentiableOn ℂ (fun y : ℂ => y - a) upperHalf :=
    differentiableOn_id.sub_const a
  have hformula : DifferentiableOn ℂ (fun y : ℂ =>
      (deriv V y + deriv c 0) / (y - a) ^ 2 -
        2 * (V y - V a) / (y - a) ^ 3) upperHalf :=
    (((hV.deriv isOpen_upperHalf).add
      (differentiableOn_const (𝕜 := ℂ) (deriv c 0))).fun_div (hden.fun_pow 2)
      (fun y hy => pow_ne_zero 2 (hne y hy))).fun_sub
      (((hV.sub_const (V a)).const_mul 2).fun_div (hden.fun_pow 3)
        (fun y hy => pow_ne_zero 3 (hne y hy)))
  exact hformula.congr hEq

/-- The actual reflected inner input is smooth on the original upper half-plane. -/
theorem actual_reflected_inner_input_spatial_smooth
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    {Γ : Subgroup Deck}
    (hp : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Γ pS)
    (q : HolomorphicQuadraticDifferential S.toRiemannAtlas) (z : ℍ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (SourceKernel.upperExtension (fun η : ℍ => harmonicPlane S pS q η *
        conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q η 0) z))) upperHalf := by
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isManifold
  let Ψ : ℂ → ℂ := fun y => deriv (fun t : ℂ =>
    dz (canonicalBiparameterFamily S pS q 0 t) y *
      dz (canonicalBiparameterFamily S pS q 0 t) (conj (z : ℂ)) /
      (canonicalBiparameterFamily S pS q 0 t y -
        canonicalBiparameterFamily S pS q 0 t (conj (z : ℂ))) ^ 2) 0
  have hΨ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ upperHalf :=
    ((actual_passive_cross_derivative_holomorphic S pS hp q z).contDiffOn
      isOpen_upperHalf).restrict_scalars ℝ
  have hQ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (QuadraticBergman.uniformizedQuadratic S pS q) upperHalf :=
    ((utm_liftQD_differentiableOn q.property hp).contDiffOn isOpen_upperHalf).restrict_scalars ℝ
  have him : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℂ => (y.im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
  have hμ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (harmonicPlane S pS q) upperHalf :=
    (him.pow 2).contDiffOn.mul (Complex.conjCLE.contDiff.comp_contDiffOn hQ)
  apply (hμ.mul hΨ).congr
  intro y hy
  have he := (actual_cross_kernel_passive_first_at_zero S pS hcomm hp q z
    (⟨y, hy⟩ : ℍ)).deriv
  simp only [SourceKernel.upperExtension, show 0 < y.im from hy, dite_true]
  rw [← he]

/-- The lower inner radial limit is fixed before taking the upper outer
radial limit. Both principal values exist for the actual smooth L2 input,
and the actual mixed kernel derivative has this ordered representative
almost everywhere on the original upper half-plane. -/
theorem canonicalBiparameterKernel_mixed_ordered_principal_values_of_commutator
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    {Γ : Subgroup Deck}
    (hp : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Γ pS)
    (q : HolomorphicQuadraticDifferential S.toRiemannAtlas) (z : ℍ) :
    let K := fun (s t : ℂ) (η : ℍ) =>
      dz (canonicalBiparameterFamily S pS q s t) η *
        dz (canonicalBiparameterFamily S pS q s t) (conj (z : ℂ)) /
        (canonicalBiparameterFamily S pS q s t η -
          canonicalBiparameterFamily S pS q s t (conj (z : ℂ))) ^ 2
    let W := fun t => SourceKernel.upperExtension (fun η => harmonicPlane S pS q η * K 0 t η)
    let B₁ := fun x : ℍ => upperHalf.indicator (fun η : ℂ =>
      -(1 / Real.pi : ℂ) * ∫ w : ℂ in upperHalf,
        conj (harmonicPlane S pS q w) / ((conj w - x) ^ 2 * (conj w - η) ^ 2))
    let J₂ := SourceKernel.upperExtension (fun η => harmonicPlane S pS q η *
      conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q η 0) z))
    MemLp J₂ 2 (volume : Measure ℂ) ∧
      (∀ η : ℍ, SourceKernel.PrincipalValueExists
        (canonicalPassiveWeightedKernelInput S pS q η 0) z) ∧
      (∀ x : ℍ, SourceKernel.PrincipalValueExists J₂ x) ∧
      ∀ᵐ x : ℍ ∂flatArea,
        Integrable (fun η : ℂ => W 0 η * B₁ x η) volume ∧
        HasDerivAt (fun t : ℂ => deriv (fun s : ℂ => K s t x) 0)
          (hilbertHSmooth J₂ x - (1 / Real.pi : ℂ) * ∫ η : ℂ, W 0 η * B₁ x η) 0 := by
  dsimp only
  obtain ⟨hJ₂, hC⟩ :=
    canonicalBiparameterKernel_mixed_reflected_inner_of_commutator S pS hcomm hp q z
  let J₂ := SourceKernel.upperExtension (fun η : ℍ => harmonicPlane S pS q η *
    conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q η 0) z))
  have hJs := actual_reflected_inner_input_spatial_smooth S pS hcomm hp q z
  have houter (x : ℍ) : SourceKernel.PrincipalValueExists J₂ x :=
    SourceKernel.principalValueExists_of_memLp_contDiffOn_upper J₂ hJ₂ (hJs.of_le (by simp)) x
  have hinner (η : ℍ) : SourceKernel.PrincipalValueExists
      (canonicalPassiveWeightedKernelInput S pS q η 0) z := by
    obtain ⟨εL, _, hεL, _, hLp⟩ :=
      canonicalPassiveWeightedKernelInput_uniform_memLp_two S pS hp q η
    obtain ⟨εS, hεS, hs⟩ := actual_passive_weighted_input_spatial_smooth S pS hp q η
    exact SourceKernel.principalValueExists_of_memLp_contDiffOn_upper _
      (hLp 0 (by simpa only [norm_zero] using hεL)).1
      ((hs 0 (by simpa only [norm_zero] using hεS)).of_le (by simp)) z
  have hH := SourceKernel.hilbertHSmooth_eq_hilbertH_ae_upper J₂ hJ₂ hJs
  change ∀ᵐ y : ℂ ∂(volume : Measure ℂ).restrict upperHalf,
    hilbertHSmooth J₂ y = hilbertH J₂ y at hH
  rw [← map_flat_coe, UpperHalfPlane.measurableEmbedding_coe.ae_map_iff] at hH
  refine ⟨hJ₂, hinner, houter, ?_⟩
  filter_upwards [hC, hH] with x hx hHx
  exact ⟨hx.1, hx.2.congr_deriv (by rw [← hHx])⟩

/-- The actual square-kernel integrand has its mixed derivative expressed by
the ordinary cross term, the ordered inner-then-outer principal value, and
the product of the two independent principal values. The derivative order
here is passive after active; no singular integration orders are exchanged. -/
theorem canonicalBiparameterKernelIntegrand_mixed_three_terms_of_commutator
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    {Γ : Subgroup Deck}
    (hp : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Γ pS)
    (q qtest : HolomorphicQuadraticDifferential S.toRiemannAtlas) (z : ℍ) :
    let a : ℂ := conj (z : ℂ)
    let k := fun x : ℍ => 1 / ((x : ℂ) - a) ^ 2
    let P := fun x : ℍ => hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q z 0) x
    let Q := fun x : ℍ => conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q x 0) z)
    let J₂ := SourceKernel.upperExtension (fun η => harmonicPlane S pS q η * Q η)
    let D := fun x : ℍ => ∫ η : ℂ in upperHalf,
      harmonicPlane S pS q η / (η - a) ^ 2 *
        ∫ w : ℂ in upperHalf,
          conj (harmonicPlane S pS q w) / ((conj w - x) ^ 2 * (conj w - η) ^ 2)
    let B₁ := fun x : ℍ => k x * D x
    let B₂ := fun x : ℍ => (Real.pi : ℂ) ^ 2 * k x * hilbertHSmooth J₂ x
    let B₃ := fun x : ℍ => (-(Real.pi : ℂ) * P x) * (-(Real.pi : ℂ) * Q x)
    (∀ η : ℍ, SourceKernel.PrincipalValueExists
      (canonicalPassiveWeightedKernelInput S pS q η 0) z) ∧
    (∀ x : ℍ, SourceKernel.PrincipalValueExists J₂ x) ∧
    (∀ x : ℍ, SourceKernel.PrincipalValueExists
      (canonicalPassiveWeightedKernelInput S pS q z 0) x) ∧
    ∀ᵐ x : ℍ ∂flatArea,
      (∀ᵐ η : ℂ ∂(volume : Measure ℂ).restrict upperHalf,
        IntegrableOn (fun w : ℂ => conj (harmonicPlane S pS q w) /
          ((conj w - x) ^ 2 * (conj w - η) ^ 2)) upperHalf) ∧
      IntegrableOn (fun η : ℂ => harmonicPlane S pS q η / (η - a) ^ 2 *
        ∫ w : ℂ in upperHalf,
          conj (harmonicPlane S pS q w) / ((conj w - x) ^ 2 * (conj w - η) ^ 2)) upperHalf ∧
      HasDerivAt (fun t : ℂ => deriv (fun s : ℂ =>
        canonicalBiparameterKernelIntegrand S pS q qtest s t x z) 0)
        ((2 / (Real.pi : ℂ) ^ 2) * conj (harmonicPlane S pS qtest z) *
          (B₁ x + B₂ x + B₃ x)) 0 := by
  dsimp only
  obtain ⟨_, hinner, houter, hC⟩ :=
    canonicalBiparameterKernel_mixed_ordered_principal_values_of_commutator S pS hcomm hp q z
  obtain ⟨εH, hεH, hhol⟩ := actual_cross_kernel_separately_holomorphic S pS hp q
  let a : ℂ := conj (z : ℂ)
  let K := fun (s t : ℂ) (x : ℍ) =>
    dz (canonicalBiparameterFamily S pS q s t) x *
      dz (canonicalBiparameterFamily S pS q s t) a /
      (canonicalBiparameterFamily S pS q s t x - canonicalBiparameterFamily S pS q s t a) ^ 2
  let W := fun t => SourceKernel.upperExtension (fun η => harmonicPlane S pS q η * K 0 t η)
  let P := fun x : ℍ => hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q z 0) x
  let Q := fun x : ℍ => conj (hilbertHSmooth (canonicalPassiveWeightedKernelInput S pS q x 0) z)
  let J₂ := SourceKernel.upperExtension (fun η => harmonicPlane S pS q η * Q η)
  have hF0 : canonicalBiparameterFamily S pS q 0 0 = id := by
    simpa only [map_zero] using
      (canonicalBiparameterFamily_diagonal S pS q 0).trans (canonicalFamily_zero S pS q)
  have hdz0 : dz (id : ℂ → ℂ) = fun _ => 1 := by
    funext y
    simp only [dz, fderiv_id, ContinuousLinearMap.id_apply]
    rw [I_mul_I]
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hupper (x : ℍ) : SourceKernel.PrincipalValueExists
      (canonicalPassiveWeightedKernelInput S pS q z 0) x := by
    obtain ⟨εL, _, hεL, _, hLp⟩ :=
      canonicalPassiveWeightedKernelInput_uniform_memLp_two S pS hp q z
    obtain ⟨εS, hεS, hs⟩ := actual_passive_weighted_input_spatial_smooth S pS hp q z
    exact SourceKernel.principalValueExists_of_memLp_contDiffOn_upper _
      (hLp 0 (by simpa only [norm_zero] using hεL)).1
      ((hs 0 (by simpa only [norm_zero] using hεS)).of_le (by simp)) x
  refine ⟨hinner, houter, hupper, ?_⟩
  filter_upwards [hC] with x hx
  have hcross : ∀ᵐ η : ℂ ∂(volume : Measure ℂ).restrict upperHalf,
      IntegrableOn (fun w : ℂ => conj (harmonicPlane S pS q w) /
        ((conj w - x) ^ 2 * (conj w - η) ^ 2)) upperHalf := by
    filter_upwards [ae_restrict_mem isOpen_upperHalf.measurableSet,
      ae_restrict_of_ae (volume.ae_ne (x : ℂ))] with η hη hηne
    exact (actual_passive_regular_input_first_variation S pS hp q x (⟨η, hη⟩ : ℍ)
      (fun he => hηne he.symm)).1
  let k : ℂ := 1 / ((x : ℂ) - a) ^ 2
  let L : ℂ → ℂ := fun t => deriv (fun s : ℂ => K s t x) 0
  let E : ℂ → ℂ := fun η => ∫ w : ℂ in upperHalf,
    conj (harmonicPlane S pS q w) / ((conj w - x) ^ 2 * (conj w - η) ^ 2)
  let B : ℂ → ℂ := upperHalf.indicator (fun η => -(1 / Real.pi : ℂ) * E η)
  let raw : ℂ → ℂ := fun η => harmonicPlane S pS q η / (η - a) ^ 2 * E η
  let rawExt := upperHalf.indicator raw
  let D : ℂ := ∫ η : ℂ in upperHalf, raw η
  have hprod : (fun η : ℂ => W 0 η * B η) = fun η => -(1 / Real.pi : ℂ) * rawExt η := by
    funext η
    by_cases hη : η ∈ upperHalf
    · simp only [W, K, B, rawExt, raw, SourceKernel.upperExtension,
        show 0 < η.im from hη, dite_true, indicator_of_mem hη, hF0, hdz0, id_eq, one_mul]
      ring
    · simp only [W, B, rawExt, SourceKernel.upperExtension,
        show ¬0 < η.im from hη, dite_false, indicator_of_notMem hη, mul_zero]
  have hbase : Integrable (fun η : ℂ => W 0 η * B η) volume := hx.1
  have hraw : Integrable rawExt volume := by
    apply (hbase.const_mul (-(Real.pi : ℂ))).congr
    exact Eventually.of_forall (fun η => by
      change -(Real.pi : ℂ) * (W 0 η * B η) = rawExt η
      rw [congrFun hprod η]
      field_simp [hpi])
  have hrawH : IntegrableOn raw upperHalf :=
    hraw.integrableOn.congr_fun (fun η hη => indicator_of_mem hη raw)
      isOpen_upperHalf.measurableSet
  have hCorr : (∫ η : ℂ, W 0 η * B η) = -(1 / Real.pi : ℂ) * D := by
    rw [hprod, integral_const_mul, integral_indicator isOpen_upperHalf.measurableSet]
  have hmixed : HasDerivAt L (hilbertHSmooth J₂ x + D / (Real.pi : ℂ) ^ 2) 0 := by
    apply hx.2.congr_deriv
    rw [hCorr]
    field_simp [hpi]
    ring
  obtain ⟨εA, hεA, hA⟩ :=
    canonicalBiparameterKernel_active_first_variation_of_commutator S pS hcomm hp q z x
  have hR0 : canonicalPassiveRegularKernelInput S pS q x 0 = 0 := by
    funext η
    by_cases hη : η ∈ upperHalf
    · simp only [canonicalPassiveRegularKernelInput, indicator_of_mem hη, hF0, hdz0,
        id_eq, one_mul, sub_self, Pi.zero_apply]
    · simp only [canonicalPassiveRegularKernelInput, indicator_of_notMem hη, Pi.zero_apply]
  have hL0 : L 0 = P x := by
    have h := (hA 0 (by simpa only [norm_zero] using hεA)).2.2.deriv
    simpa only [L, K, P, a, hF0, hdz0, hR0, Pi.zero_apply, mul_zero,
      integral_zero, sub_zero, one_mul] using h
  have hK0 : K 0 0 x = k := by simp only [K, k, hF0, hdz0, id_eq, one_mul]
  have hQ : HasDerivAt (fun t : ℂ => K 0 t x) (Q x) 0 :=
    actual_cross_kernel_passive_first_at_zero S pS hcomm hp q z x
  have hG := ((hQ.fun_mul hmixed).const_mul (2 : ℂ)).mul_const
    (conj (harmonicPlane S pS qtest z))
  have heq : (fun t : ℂ => deriv (fun s : ℂ =>
      canonicalBiparameterKernelIntegrand S pS q qtest s t x z) 0) =ᶠ[𝓝 0]
      fun t => 2 * (K 0 t x * L t) * conj (harmonicPlane S pS qtest z) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hεH] with t ht
    have hK : DifferentiableAt ℂ (fun s : ℂ => K s t x) 0 :=
      ((hhol z x).1 t ht).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hεH))
    have hd := (hK.hasDerivAt.fun_pow 2).mul_const (conj (harmonicPlane S pS qtest z))
    change deriv (fun s : ℂ => (K s t x) ^ 2 * conj (harmonicPlane S pS qtest z)) 0 = _
    rw [hd.deriv]
    ring
  refine ⟨hcross, hrawH, (hG.congr_of_eventuallyEq heq).congr_deriv ?_⟩
  rw [hL0, hK0]
  change 2 * (Q x * P x + k * (hilbertHSmooth J₂ x + D / (Real.pi : ℂ) ^ 2)) *
      conj (harmonicPlane S pS qtest z) =
    (2 / (Real.pi : ℂ) ^ 2) * conj (harmonicPlane S pS qtest z) *
      (k * D + (Real.pi : ℂ) ^ 2 * k * hilbertHSmooth J₂ x +
        (-(Real.pi : ℂ) * P x) * (-(Real.pi : ℂ) * Q x))
  field_simp [hpi]
  ring


end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
