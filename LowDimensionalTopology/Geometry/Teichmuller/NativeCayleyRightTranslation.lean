module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscWPDefinitions
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCayleyDiscNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.NativeGammaCoefficientTransport
public import LowDimensionalTopology.External.LiZhongQC.Ch05.S20_SchwarzDomains

/-! # The actual right-translation direction under disc normalization

The native compatible derivative is transported through the same two Cayley
maps. The source right-translation formula then differs by precisely the
derivative phase of the conformal normalization already obtained for that
coefficient. Quasiconformality supplies both the differentiability locus and
the passage to almost every point of the image disc.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open GammaMeasurableBeltrami LiZhongQC Hyperbolic
open WeilPetersson WeilPetersson.SourceKernel WeightedQuadraticBergman

variable {Γ : Subgroup Deck}

private theorem nativeCayleyMap_formula (ν : Ball Γ) :
    nativeCayleyMap ν = cayleyFormula ∘ (normalizedMap ν ∘ inverseCayleyFormula) := by
  funext z
  simp only [nativeCayleyMap, Function.comp_def, cayley, cayleyFormula, cayleyInv,
    inverseCayleyFormula, div_eq_mul_inv, mul_assoc]

private theorem inverseCayleyDerivative_ne_zero {z : ℂ} (hz : z ∈ unitDisc) :
    inverseCayleyDerivative z ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (pow_ne_zero 2 (inverseCayley_denom_ne_zero
      (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))))

private theorem cayleyDerivative_ne_zero {z : ℂ} (hz : 0 < z.im) :
    cayleyDerivative z ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (pow_ne_zero 2 (Hyperbolic.cayley_denom_ne_zero (UpperHalfPlane.mk z hz)))

private theorem nativeCayleyMap_dz (ν : Ball Γ) {z : ℂ} (hz : z ∈ unitDisc)
    (hf : DifferentiableAt ℝ (normalizedMap ν) (inverseCayleyFormula z)) :
    dz (nativeCayleyMap ν) z =
      cayleyDerivative (normalizedMap ν (inverseCayleyFormula z)) *
        dz (normalizedMap ν) (inverseCayleyFormula z) * inverseCayleyDerivative z := by
  have hi : HasDerivAt inverseCayleyFormula (inverseCayleyDerivative z) z :=
    hasDerivAt_inverseCayleyFormula (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))
  have ho : HasDerivAt cayleyFormula
      (cayleyDerivative (normalizedMap ν (inverseCayleyFormula z)))
      (normalizedMap ν (inverseCayleyFormula z)) :=
    hasDerivAt_cayleyFormula (UpperHalfPlane.mk _
      (normalizedMap_mapsTo_upper ν (inverseCayley_mapsTo hz)))
  rw [nativeCayleyMap_formula,
    (eq6_5 (hf.comp z (hi.differentiableAt.restrictScalars ℝ)) ho.differentiableAt).1,
    (eq6_4 hi.differentiableAt hf).1, hi.deriv]
  dsimp only [Function.comp_def]
  rw [ho.deriv]
  ring

private theorem cayley_transport_scalar (m b d c t s : ℂ)
    (hb : ‖b‖ < 1) (hd : d ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0)
    (hs : s * c = 1) :
    (m / (1 - conj b * b) * (d / conj d)) * (conj s / s) =
      (m * (conj t / t)) / (1 - (‖b‖ : ℂ) ^ 2) *
        ((c * d * t) / conj (c * d * t)) := by
  have hb2 : conj b * b = (‖b‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj']
  have hden : (1 : ℂ) - (‖b‖ : ℂ) ^ 2 ≠ 0 := by
    have hdenR : (1 : ℝ) - ‖b‖ ^ 2 ≠ 0 := by
      nlinarith [norm_nonneg b]
    exact_mod_cast hdenR
  have hsval : s = 1 / c := (eq_div_iff hc).mpr hs
  rw [hb2, hsval]
  simp only [map_mul, map_div₀, map_one]
  field_simp [hd, hc, ht, hden, star_ne_zero.mpr hd,
    star_ne_zero.mpr hc, star_ne_zero.mpr ht]

/-- The genuine native derivative has the disc right-translation formula
with the actual transported coefficient and the actual Cayley-conjugated map. -/
theorem nativeCayleyMap_gammaDerivative_ae
    (hΓ : IsFuchsian Γ) (ν : Ball Γ) (μ : Space Γ) :
    ∀ᵐ z ∂(volume.restrict unitDisc),
      cayleyBeltrami (gammaDerivative hΓ ν μ).val (nativeCayleyMap ν z) =
        cayleyBeltrami μ.val z / (1 - (‖nativeCayleyCoefficient ν z‖ : ℂ) ^ 2) *
          (dz (nativeCayleyMap ν) z / conj (dz (nativeCayleyMap ν) z)) := by
  have htransport : ∀ᵐ z : ℍ ∂volume,
      (gammaDerivative hΓ ν μ).val (normalizedUpperEquiv ν z) =
        μ.val z / (1 - conj (ν.val.val z) * ν.val.val z) *
          (dz (normalizedMap ν) z / conj (dz (normalizedMap ν) z)) := by
    filter_upwards [(normalizedUpperEquiv_quasiMeasurePreserving ν).ae
      (ambientDerivative_coe_ae ν μ.val)] with z hz
    simpa only [gammaDerivative_val, Equiv.symm_apply_apply, derivativePhase] using hz
  have hplane : ∀ᵐ z ∂(volume.restrict upperHalf),
      planeRepresentative (gammaDerivative hΓ ν μ).val (normalizedMap ν z) =
        planeRepresentative μ.val z /
          (1 - conj (planeRepresentative ν.val.val z) * planeRepresentative ν.val.val z) *
          (dz (normalizedMap ν) z / conj (dz (normalizedMap ν) z)) ∧
      ‖planeRepresentative ν.val.val z‖ < 1 ∧ dz (normalizedMap ν) z ≠ 0 := by
    apply ae_plane_iff.mpr
    filter_upwards [htransport, lpInfinity_norm_ae_le ν.val.val,
      norm_derivativePhase_ae ν] with z hz hb hd
    have he : planeRepresentative (gammaDerivative hΓ ν μ).val (normalizedMap ν z) =
        (gammaDerivative hΓ ν μ).val (normalizedUpperEquiv ν z) :=
      planeRepresentative_coe _ (normalizedUpperEquiv ν z)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [he, planeRepresentative_coe] using hz
    · simpa only [planeRepresentative_coe] using hb.trans_lt (Ball.norm_lt_one ν)
    · intro hzero
      simp [derivativePhase, hzero] at hd
  obtain ⟨K, hK, _⟩ := normalizedMap_spec ν
  have hdiff : ∀ᵐ z ∂(volume.restrict upperHalf), DifferentiableAt ℝ (normalizedMap ν) z := by
    apply ae_restrict_of_ae
    simpa only [Measure.restrict_univ] using thm9_3_differentiable_ae hK
  have hI : IsKQC cayleyInv unitDisc 1 :=
    isKQC_one_of_conformal isOpen_ball s35a_x_isConformalOnto_cayleyInv
  filter_upwards [s23_c2_ae_pullback hI
    s35a_x_isConformalOnto_cayleyInv.2.2.subset hplane,
    s23_c2_ae_pullback hI s35a_x_isConformalOnto_cayleyInv.2.2.subset hdiff,
    ae_restrict_mem isOpen_ball.measurableSet] with z hz hf hzD
  have hi : cayleyInv z = inverseCayleyFormula z := by
    simp only [cayleyInv, inverseCayleyFormula, div_eq_mul_inv, mul_assoc]
  rw [hi] at hz hf
  have hF : 0 < (normalizedMap ν (inverseCayleyFormula z)).im :=
    normalizedMap_mapsTo_upper ν (inverseCayley_mapsTo hzD)
  have ht : inverseCayleyDerivative z ≠ 0 := inverseCayleyDerivative_ne_zero hzD
  have hphase : ‖conj (inverseCayleyDerivative z) / inverseCayleyDerivative z‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr ht)]
  have hnorm : ‖nativeCayleyCoefficient ν z‖ =
      ‖planeRepresentative ν.val.val (inverseCayleyFormula z)‖ := by
    rw [nativeCayleyCoefficient_eq_cayleyBeltrami ν hzD]
    change ‖planeRepresentative ν.val.val (inverseCayleyFormula z) *
      (conj (inverseCayleyDerivative z) / inverseCayleyDerivative z)‖ = _
    rw [norm_mul, hphase, mul_one]
  have hN : nativeCayleyMap ν z = cayleyFormula (normalizedMap ν (inverseCayleyFormula z)) :=
    congrFun (nativeCayleyMap_formula ν) z
  rw [hnorm, nativeCayleyMap_dz ν hzD hf]
  simp only [cayleyBeltrami]
  rw [hN, inverseCayley_cayley hF]
  change planeRepresentative (gammaDerivative hΓ ν μ).val
        (normalizedMap ν (inverseCayleyFormula z)) *
      (conj (inverseCayleyDerivative (cayleyFormula (normalizedMap ν (inverseCayleyFormula z)))) /
        inverseCayleyDerivative (cayleyFormula (normalizedMap ν (inverseCayleyFormula z)))) = _
  rw [hz.1]
  exact cayley_transport_scalar
    (planeRepresentative μ.val (inverseCayleyFormula z))
    (planeRepresentative ν.val.val (inverseCayleyFormula z))
    (dz (normalizedMap ν) (inverseCayleyFormula z))
    (cayleyDerivative (normalizedMap ν (inverseCayleyFormula z)))
    (inverseCayleyDerivative z)
    (inverseCayleyDerivative (cayleyFormula (normalizedMap ν (inverseCayleyFormula z))))
    hz.2.1 hz.2.2 (cayleyDerivative_ne_zero hF) ht (inverseCayleyDerivative_cayley hF)

/-- For the actual same-coefficient normalization, the source transported
direction has precisely the native derivative's conformal phase on the disc. -/
theorem RnmD_cayleyBeltrami_normalization_ae
    (hΓ : IsFuchsian Γ) (ν : Ball Γ) (κ : ℂ → ℂ)
    (hκae : nativeCayleyCoefficient ν =ᵐ[volume.restrict unitDisc] κ)
    (A : ℂ → ℂ) (hA : IsConformalOnto A unitDisc unitDisc)
    (hWA : ∀ z ∈ unitDisc, TakhtajanTeo.wD κ z = A (nativeCayleyMap ν z))
    (μ : Space Γ) :
    ∀ᵐ z ∂(volume.restrict unitDisc),
      TakhtajanTeo.RnmD (cayleyBeltrami μ.val) κ (A z) *
          (conj (deriv A z) / deriv A z) =
        cayleyBeltrami (gammaDerivative hΓ ν μ).val z := by
  obtain ⟨k, hk0, hk1, hκ⟩ := nativeCayleyCoefficient_isBeltrami ν
  have hκ' : IsBeltramiCoeff κ unitDisc k := by
    refine ⟨hκ.1.congr hκae, ?_⟩
    filter_upwards [hκ.2, hκae] with z hz he
    simpa only [he] using hz
  obtain ⟨KW, hW⟩ := (TakhtajanTeo.wD_spec hk0 hk1 hκ').1
  have hWinj : Function.Injective (TakhtajanTeo.wD κ) :=
    fun x y h => hW.2.2.1.2.1 (mem_univ x) (mem_univ y) h
  have hR (z : ℂ) : TakhtajanTeo.RnmD (cayleyBeltrami μ.val) κ (TakhtajanTeo.wD κ z) =
      cayleyBeltrami μ.val z / (1 - (‖κ z‖ : ℂ) ^ 2) *
        (dz (TakhtajanTeo.wD κ) z / conj (dz (TakhtajanTeo.wD κ) z)) := by
    unfold TakhtajanTeo.RnmD
    dsimp only
    rw [Function.leftInverse_invFun hWinj z]
  obtain ⟨KN, hN⟩ := nativeCayleyMap_quasiconformal ν
  have hsrc : ∀ᵐ u ∂(volume.restrict unitDisc),
      TakhtajanTeo.RnmD (cayleyBeltrami μ.val) κ (A (nativeCayleyMap ν u)) *
          (conj (deriv A (nativeCayleyMap ν u)) / deriv A (nativeCayleyMap ν u)) =
        cayleyBeltrami (gammaDerivative hΓ ν μ).val (nativeCayleyMap ν u) := by
    filter_upwards [nativeCayleyMap_gammaDerivative_ae hΓ ν μ, hκae,
      thm9_3_differentiable_ae hN, thm9_6_cor2_jacobian_pos hN,
      ae_restrict_mem isOpen_ball.measurableSet] with u hu hκu hdu hJu huD
    have hNu : nativeCayleyMap ν u ∈ unitDisc := by
      rw [← nativeCayleyMap_image ν]
      exact mem_image_of_mem _ huD
    have hAd : DifferentiableAt ℂ A (nativeCayleyMap ν u) :=
      hA.1.differentiableAt (isOpen_ball.mem_nhds hNu)
    have ha : deriv A (nativeCayleyMap ν u) ≠ 0 :=
      deriv_ne_zero_of_injOn isOpen_ball hA.1 hA.2.1 hNu
    have hd : dz (nativeCayleyMap ν) u ≠ 0 := by
      intro hzero
      unfold jacobian at hJu
      rw [hzero, norm_zero] at hJu
      nlinarith [sq_nonneg ‖dzbar (nativeCayleyMap ν) u‖]
    have he : TakhtajanTeo.wD κ =ᶠ[𝓝 u] A ∘ nativeCayleyMap ν := by
      filter_upwards [isOpen_ball.mem_nhds huD] with z hz
      exact hWA z hz
    have hderiv : dz (TakhtajanTeo.wD κ) u =
        deriv A (nativeCayleyMap ν u) * dz (nativeCayleyMap ν) u :=
      (t203_c1_dz_congr he).1.trans (eq6_5 hdu hAd).1
    rw [← hWA u huD, hR, hderiv, hu, hκu]
    generalize cayleyBeltrami μ.val u / (1 - (‖κ u‖ : ℂ) ^ 2) = b
    simp only [map_mul]
    field_simp [ha, hd, star_ne_zero.mpr ha, star_ne_zero.mpr hd]
  have hpush := abT_ae_image hN
    (p := fun z => TakhtajanTeo.RnmD (cayleyBeltrami μ.val) κ (A z) *
      (conj (deriv A z) / deriv A z) =
        cayleyBeltrami (gammaDerivative hΓ ν μ).val z) hsrc
  rwa [nativeCayleyMap_image ν] at hpush

/-- One actual normalization automorphism works for every original
compatible direction, with its derivative phase retained almost everywhere. -/
theorem nativeCayleyMap_source_RnmD_of_ae
    (hΓ : IsFuchsian Γ) (ν : Ball Γ) (κ : ℂ → ℂ)
    (hκae : nativeCayleyCoefficient ν =ᵐ[volume.restrict unitDisc] κ) :
    ∃ A : ℂ → ℂ, IsConformalOnto A unitDisc unitDisc ∧
      (∀ z ∈ unitDisc, TakhtajanTeo.wD κ z = A (nativeCayleyMap ν z)) ∧
      ∀ μ : Space Γ, ∀ᵐ z ∂(volume.restrict unitDisc),
        TakhtajanTeo.RnmD (cayleyBeltrami μ.val) κ (A z) *
            (conj (deriv A z) / deriv A z) =
          cayleyBeltrami (gammaDerivative hΓ ν μ).val z := by
  obtain ⟨A, hA, hWA⟩ := nativeCayleyMap_source_normalization_of_ae ν κ hκae
  exact ⟨A, hA, hWA, fun μ => RnmD_cayleyBeltrami_normalization_ae hΓ ν κ hκae A hA hWA μ⟩

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
