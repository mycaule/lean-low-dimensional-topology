module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCayleyPairing
public import LowDimensionalTopology.Geometry.Teichmuller.FundamentalPetersson

/-! # Absolute convergence of the same Cayley transported WP integral -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson

open Hyperbolic WeightedQuadraticBergman SourceKernel

private theorem cayley_density_product (μ ν : ℍ → ℂ) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    |(inverseCayleyRealFDeriv w).det| •
        upperExtension (fun z => (((z.im ^ 2)⁻¹ : ℝ) : ℂ) * μ z * conj (ν z))
          (inverseCayleyFormula w) =
      (discAreaDensity w : ℂ) * cayleyBeltrami μ w * conj (cayleyBeltrami ν w) := by
  have hpos : 0 < (inverseCayleyFormula w).im := inverseCayley_mapsTo hw
  have ha : inverseCayleyDerivative w ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (pow_ne_zero 2 (inverseCayley_denom_ne_zero
        (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))))
  have hca : conj (inverseCayleyDerivative w) ≠ 0 := star_ne_zero.mpr ha
  have hdens := inverseCayley_area_density
    (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
  have hdensC : ((|(inverseCayleyRealFDeriv w).det| : ℝ) : ℂ) *
      ((((inverseCayleyFormula w).im ^ 2)⁻¹ : ℝ) : ℂ) =
        (discAreaDensity w : ℂ) := by
    exact_mod_cast (by simpa only [Complex.UnitDisc.coe_mk, one_div] using hdens)
  simp only [Complex.real_smul, cayleyBeltrami, upperExtension, dite_eq_left hpos,
    map_mul, map_div₀, Complex.conj_conj, UpperHalfPlane.mk_im]
  rw [← hdensC]
  field_simp [ha, hca]

/-- Absolute convergence is transported in both directions on the actual
region, with the exact density and Beltrami phase. -/
theorem beltrami_integrableOn_iff_cayley (F : Set ℍ) (hF : MeasurableSet F)
    (μ ν : ℍ → ℂ) :
    IntegrableOn (fun z : ℍ => (((z.im ^ 2)⁻¹ : ℝ) : ℂ) * μ z * conj (ν z))
        F flatArea ↔
      IntegrableOn (fun w => (discAreaDensity w : ℂ) *
        cayleyBeltrami μ w * conj (cayleyBeltrami ν w)) (cayleyRegion F) := by
  let G : ℂ → ℂ := upperExtension
    (fun z => (((z.im ^ 2)⁻¹ : ℝ) : ℂ) * μ z * conj (ν z))
  have hS := cayleyRegion_measurable F hF
  have hSD : cayleyRegion F ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨z, _, rfl⟩
    exact mem_ball_zero_iff.mpr (cayley_mem_disc z)
  have hflat : IntegrableOn G (UpperHalfPlane.coe '' F) ↔
      IntegrableOn (fun z : ℍ => (((z.im ^ 2)⁻¹ : ℝ) : ℂ) * μ z * conj (ν z))
        F flatArea := by
    have h := UpperHalfPlane.measurableEmbedding_coe.integrableOn_iff_comap
      (μ := (volume : Measure ℂ)) (f := G) (image_subset_range UpperHalfPlane.coe F)
    rw [UpperHalfPlane.coe_injective.preimage_image] at h
    have hsame : (fun z : ℍ => G z) =
        fun z : ℍ => (((z.im ^ 2)⁻¹ : ℝ) : ℂ) * μ z * conj (ν z) := by
      funext z
      simp [G, upperExtension, z.im_pos]
    simpa only [Function.comp_def, hsame] using h
  have hchange := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (f := inverseCayleyFormula) (f' := inverseCayleyRealFDeriv) hS
    (fun w hw => (hasFDerivAt_inverseCayley_real
      (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp (hSD hw)))).hasFDerivWithinAt)
    (inverseCayley_injOn_disk.mono hSD) G
  rw [inverseCayley_image_cayleyRegion] at hchange
  exact hflat.symm.trans (hchange.trans
    (integrableOn_congr_fun (fun w hw => cayley_density_product μ ν (hSD hw)) hS))

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

open Surfaces WeilPetersson

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

include hp hF in
/-- The actual finite-type harmonic directions give an absolutely convergent
disc pairing on every transported genuine fundamental region. -/
theorem cayley_coefficient_pairing_integrable
    (q r : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    IntegrableOn (fun w => (Hyperbolic.discAreaDensity w : ℂ) *
      cayleyBeltrami (coefficient R p q) w * conj (cayleyBeltrami (coefficient R p r) w))
        (cayleyRegion F) := by
  apply (beltrami_integrableOn_iff_cayley F hF.1.measurableSet _ _).mp
  refine (quadratic_integrand_integrableOn_fundamental R P p hp hF r q).congr_fun ?_
    hF.1.measurableSet
  intro z _
  simp only [coefficient, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj,
    Complex.ofReal_inv, Complex.ofReal_pow]
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
  field_simp [hy]

end LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami
