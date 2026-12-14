module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalDiscHarmonicReflection
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCayleyDiscNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.NativeGammaSourceRealization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSameJClassSquare
public import LowDimensionalTopology.External.LiZhongQC.Ch11.S35_DiscTeichmullerMaps

/-!
# Actual mirror coefficients in the source disc coordinates

The mirror coefficient is the same fixed reflection used in the original
given-involution coefficient square. Its native realization has precisely
the conjugate Cayley coefficient almost everywhere. The actual inverse
Cayley derivative phase is retained throughout.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection

open LiZhongQC TakhtajanTeo GammaMeasurableBeltrami BersWeighted
open NormalizedCoefficientTransport WeilPetersson Surfaces

private theorem cayleyInv_conj (w : ℂ) : cayleyInv (conj w) = -conj (cayleyInv w) := by
  simp only [cayleyInv, map_div₀, map_mul, map_sub, map_add, map_one,
    Complex.conj_I, neg_mul, neg_div, neg_neg]

private theorem deriv_cayleyInv_conj {w : ℂ} (hw : w ∈ unitDisc) :
    deriv cayleyInv (conj w) = -conj (deriv cayleyInv w) := by
  have hne : (1 : ℂ) - w ≠ 0 := by
    intro h
    have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [← sub_eq_zero.mp h, norm_one] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt
  have hne' : (1 : ℂ) - conj w ≠ 0 := by
    simpa only [map_sub, map_one] using (map_ne_zero conj).mpr hne
  rw [(h35b_hasDerivAt_cayleyInv hne').deriv, (h35b_hasDerivAt_cayleyInv hne).deriv]
  simp only [map_div₀, map_mul, map_pow, map_sub, map_one, map_ofNat,
    Complex.conj_I, mul_neg, neg_div, neg_neg]

theorem rawCayley_fixedReflection (μ : ℂ → ℂ) {w : ℂ} (hw : w ∈ unitDisc) :
    conj (μ (-conj (cayleyInv w))) * (conj (deriv cayleyInv w) / deriv cayleyInv w) =
      conj (μ (cayleyInv (conj w)) *
        (conj (deriv cayleyInv (conj w)) / deriv cayleyInv (conj w))) := by
  rw [cayleyInv_conj, deriv_cayleyInv_conj hw]
  simp only [map_mul, map_div₀, map_neg, Complex.conj_conj, neg_div_neg_eq]

/-- The actual native realization of the supplied mirror source coefficient
has the exact conjugate Cayley representative almost everywhere. -/
theorem nativeCayleyCoefficient_fixedBersReflectionGamma
    {Γ Γσ : Subgroup Deck} (σ : ℍ ≃ₜ ℍ)
    (hσ : ∀ τ, (σ τ : ℂ) = -conj (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ, σ (γ • τ) = γ₀ • σ τ)
    (ν : Ball Γ) :
    nativeCayleyCoefficient (fromSourceGamma
        (fixedBersReflectionGamma σ hσ hs (toSourceGamma ν))) =ᵐ[volume.restrict unitDisc]
      conjugateReflection (nativeCayleyCoefficient ν) := by
  let μσ := fixedBersReflectionGamma σ hσ hs (toSourceGamma ν)
  have hI : IsKQC cayleyInv unitDisc 1 :=
    isKQC_one_of_conformal isOpen_ball s35a_x_isConformalOnto_cayleyInv
  have hcoeff := s23_c2_ae_pullback hI s35a_x_isConformalOnto_cayleyInv.2.2.subset
    (toSourceGamma_fromSourceGamma_ae μσ)
  filter_upwards [hcoeff, ae_restrict_mem isOpen_ball.measurableSet] with w hw hwD
  change (toSourceGamma (fromSourceGamma μσ)).val.val (cayleyInv w) *
      (conj (deriv cayleyInv w) / deriv cayleyInv w) =
    conj (planeRepresentative ν.val.val (cayleyInv (conj w)) *
      (conj (deriv cayleyInv (conj w)) / deriv cayleyInv (conj w)))
  rw [hw]
  exact rawCayley_fixedReflection (planeRepresentative ν.val.val) hwD

/-- The mirror group and reflection selected by the existing original
coefficient square supply the required source representative themselves. -/
theorem originalMirror_nativeCayleyCoefficient
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (hΓ : IsFuchsian Γ) (ν : Ball Γ) :
    letI := R.toRiemannAtlas.toChartedSpace
    let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
    let Eσ := Classical.choose_spec E
    let σ := Classical.choose Eσ
    let hs := Classical.choose_spec Eσ
    nativeCayleyCoefficient (fromSourceGamma
        (fixedBersReflectionGamma σ hs.2.2.1 hs.2.2.2.1 (toSourceGamma ν)))
      =ᵐ[volume.restrict unitDisc] conjugateReflection (nativeCayleyCoefficient ν) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  exact nativeCayleyCoefficient_fixedBersReflectionGamma σ hs.2.2.1 hs.2.2.2.1 ν

/-- Every actual native coefficient and every actual coefficient direction
instantiate the source projected-reflection formula without an additional
admissibility or invariance input. -/
theorem harmonicProjD_RnmD_nativeCayley_reflection
    {Γ : Subgroup Deck} (ν : Ball Γ) (μ : Space Γ) (z : ℂ) :
    harmonicProjD
        (RnmD (conjugateReflection (cayleyBeltrami μ.val))
          (conjugateReflection (nativeCayleyCoefficient ν))) (conj z) =
      conj (harmonicProjD (RnmD (cayleyBeltrami μ.val) (nativeCayleyCoefficient ν)) z) := by
  obtain ⟨k, hk0, hk1, hν⟩ := nativeCayleyCoefficient_isBeltrami ν
  exact harmonicProjD_RnmD_conjugateReflection hk0 hk1 hν (cayleyBeltrami μ.val) z

end LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection
