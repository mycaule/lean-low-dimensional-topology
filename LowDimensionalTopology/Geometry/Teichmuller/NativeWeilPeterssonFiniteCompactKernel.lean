/-
The kernel and finite complexification follow TakhtajanTeo/Ch1/S8Gamma85.lean
(s8g_c_line2U and s8g_c_L1, credited to 下属1) and S7Cor79.s7g_c79_sig,
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
This consumer combines the already proved native pairing identity and compact
QC bound on one domain derived from the same original closed cover.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonCompactKernel
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFiniteHarmonicNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscHarmonicFamily
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicCompactKernelBound

/-! # The actual finite WP coefficients and their compact complexified kernel

One genuine compact domain for the original full matrix group supports both
the unchanged native finite coefficient formula on the real diagonal and
the proved uniform norm-integral bound on smaller complex parameter balls.
The independent complexified parameters are not assumed automorphic.
Spatial-derivative parameter regularity is a separate obligation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Metric
open scoped UpperHalfPlane ComplexConjugate BigOperators ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport LiZhongQC TakhtajanTeo

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "L" => weightedLinearBersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hp
local notation "q" => nativeWeilPeterssonHarmonicFrame (Γ := Γ) R hp hg hgenus hΓ
local notation "μ" => fun j : I => NativeHarmonicBeltrami.ofQuadratic (Γ := Γ) R p hp (q j)
local notation "N" => nativeWeilPeterssonHarmonicParameter
  (Γ := Γ) (p := p) (g := g) R hp hg hgenus hΓ
local notation "a" => nativeWeilPeterssonHalfPlaneHarmonicFrame R hp hg hgenus hΓ
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree hsmooth

/-- The same original closed cover supplies one compact domain for the
actual local coefficient identity and the uniform finite-complexification
bound. The smoothing premise is exactly the original local metric's premise;
no new density, spatial regularity, or global harmonic L2 assumption is used. -/
theorem exists_nativeWeilPeterssonFiniteCompactKernel :
    ∃ F : Set ℂ, IsFundamentalDomainH Γ F ∧ IsCompact F ∧
      (∀ (t : I → ℂ) (_ht : ‖(L).symm t‖ < 1 / 2) (j k : I),
        let W := normalizedSolution
          (finiteHarmonicComplexCoefficient a (t, fun i => conj (t i)))
        coeff (basePoint R) j k t =
          (12 / Real.pi : ℂ) * ∫ s in F, conj (a k s) *
            ∫ τ in upperHalf, a j τ *
              (dz W τ * dz W (conj s) / (W τ - W (conj s)) ^ 2) ^ 2) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, ρ < r → ∀ j k : I,
        ∃ M : ℝ≥0∞, M < ∞ ∧
          ∀ Q ∈ closedBall (0 : (I → ℂ) × (I → ℂ)) ρ,
            let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
            ∫⁻ x in F ×ˢ upperHalf,
              ‖conj (a k x.1) * (a j x.2 *
                (dz W x.2 * dz W (conj x.1) / (W x.2 - W (conj x.1)) ^ 2) ^ 2)‖ₑ ≤ M := by
  obtain ⟨F, hFD, hF, hkernel⟩ :=
    exists_compact_gGamma_kernel_domain R hp hgenus hΓ hfree
  refine ⟨F, hFD, hF, ?_, ?_⟩
  · intro t ht j k
    obtain ⟨Pt, Ut, hUt⟩ := exists_deformedHalfPlaneFundamentalRegion R hgenus hΓ hp (N t ht)
    have hcoeff := nativeWeilPeterssonLocalCoefficient_harmonicFamily_eq_gGamma
      R hp hg hgenus hΓ hfree hsmooth t ht Pt Ut hUt j k
    have hrep := hkernel (N t ht) (nativeCayleyCoefficient (N t ht))
      EventuallyEq.rfl (μ j) (μ k)
    have hf := nativeWeilPeterssonHarmonicParameter_normalizedMap R hp hg hgenus hΓ t ht
    rw [hf] at hrep
    refine hcoeff.trans (hrep.trans ?_)
    apply congrArg (fun z : ℂ => (12 / Real.pi : ℂ) * z)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hFD.1
      (nativeWeilPeterssonHalfPlaneHarmonicFrame_coe_ae R hp hg hgenus hΓ k)] with s hs
    rw [hs]
    congr 1
    apply integral_congr_ae
    filter_upwards [nativeWeilPeterssonHalfPlaneHarmonicFrame_coe_ae
      R hp hg hgenus hΓ j] with τ hτ
    rw [hτ]
  · let φ : I → ℂ → ℂ := fun i z =>
      (-1 / 2 : ℂ) * QuadraticBergman.uniformizedQuadratic R p (q i) z
    have ha : ∀ i, IsHarmonicU (a i) (φ i) :=
      nativeWeilPeterssonHalfPlaneHarmonicFrame_isHarmonicU R hp hg hgenus hΓ
    obtain ⟨r, hr, hbound⟩ :=
      finiteHarmonicComplexCoefficient_compact_weighted_kernel_bound a φ ha
    choose C hC0 hC using fun i => harmonicU_bounded (ha i)
    refine ⟨r, hr, ?_⟩
    intro ρ hρ j k
    apply hbound F hF hFD.1 ρ hρ (fun s => conj (a k s)) (a j) (C k) (C j)
    · intro s hs
      rw [Complex.norm_conj]
      exact hC k s (hFD.1 hs)
    · exact hC j

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
