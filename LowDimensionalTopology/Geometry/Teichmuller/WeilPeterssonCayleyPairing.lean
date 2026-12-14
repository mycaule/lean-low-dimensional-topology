module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSourceKernels
public import LowDimensionalTopology.Geometry.Teichmuller.WeightedQuadraticBergmanCayleyEquivalence
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The actual WP pairing under the Cayley change of model -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson

open Hyperbolic WeightedQuadraticBergman SourceKernel GammaMeasurableBeltrami

/-- The image of the given region under the actual half-plane to disc map. -/
def cayleyRegion (F : Set ℍ) : Set ℂ :=
  (fun z : ℍ => cayleyFormula z) '' F

/-- Beltrami transport uses the phase of the actual inverse Cayley derivative. -/
def cayleyBeltrami (μ : ℍ → ℂ) (w : ℂ) : ℂ :=
  upperExtension μ (inverseCayleyFormula w) *
    (conj (inverseCayleyDerivative w) / inverseCayleyDerivative w)

theorem cayleyRegion_measurable (F : Set ℍ) (hF : MeasurableSet F) :
    MeasurableSet (cayleyRegion F) := by
  exact (disc_measurableEmbedding_coe.comp
    cayleyHomeomorph.measurableEmbedding).measurableSet_image.mpr hF

theorem inverseCayley_image_cayleyRegion (F : Set ℍ) :
    inverseCayleyFormula '' cayleyRegion F = UpperHalfPlane.coe '' F := by
  rw [cayleyRegion, Set.image_image]
  congr 1
  funext z
  exact inverseCayley_cayley z.im_pos

private theorem cayleyBeltrami_product (μ ν : ℍ → ℂ) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayleyBeltrami μ w * conj (cayleyBeltrami ν w) =
      upperExtension μ (inverseCayleyFormula w) *
        conj (upperExtension ν (inverseCayleyFormula w)) := by
  have ha : inverseCayleyDerivative w ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (pow_ne_zero 2 (inverseCayley_denom_ne_zero
        (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))))
  have hca : conj (inverseCayleyDerivative w) ≠ 0 := star_ne_zero.mpr ha
  simp only [cayleyBeltrami, map_mul, map_div₀, Complex.conj_conj]
  field_simp [ha, hca]

/-- The full genuine region integral is preserved, including its density and
the first-linear Beltrami convention. No global covering-space L² premise is used. -/
theorem beltramiPairing_eq_cayley_integral (F : Set ℍ) (hF : MeasurableSet F)
    (μ ν : ℍ → ℂ) :
    beltramiPairing F μ ν =
      ∫ w in cayleyRegion F,
        (discAreaDensity w : ℂ) * cayleyBeltrami μ w * conj (cayleyBeltrami ν w) := by
  let G : ℂ → ℂ := upperExtension
    (fun z => (((z.im ^ 2)⁻¹ : ℝ) : ℂ) * μ z * conj (ν z))
  have hS : MeasurableSet (cayleyRegion F) := cayleyRegion_measurable F hF
  have hSD : cayleyRegion F ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨z, _, rfl⟩
    exact mem_ball_zero_iff.mpr (cayley_mem_disc z)
  have hFU : UpperHalfPlane.coe '' F ⊆ LiZhongQC.upperHalf := by
    rintro _ ⟨z, _, rfl⟩
    exact z.im_pos
  have hmap := UpperHalfPlane.measurableEmbedding_coe.setIntegral_map
    (μ := flatArea) G (UpperHalfPlane.coe '' F)
  rw [map_flat_coe, Measure.restrict_restrict_of_subset hFU,
    UpperHalfPlane.coe_injective.preimage_image] at hmap
  have hplane : beltramiPairing F μ ν = ∫ z in UpperHalfPlane.coe '' F, G z := by
    rw [hmap]
    unfold beltramiPairing weightedPairing
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by simp [G, upperExtension, z.im_pos]
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := inverseCayleyFormula) (f' := inverseCayleyRealFDeriv) hS
    (fun w hw => (hasFDerivAt_inverseCayley_real
      (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp (hSD hw)))).hasFDerivWithinAt)
    (inverseCayley_injOn_disk.mono hSD) G
  rw [inverseCayley_image_cayleyRegion] at hchange
  refine hplane.trans (hchange.trans ?_)
  apply setIntegral_congr_fun hS
  intro w hw
  change |(inverseCayleyRealFDeriv w).det| • G (inverseCayleyFormula w) =
    (discAreaDensity w : ℂ) * cayleyBeltrami μ w * conj (cayleyBeltrami ν w)
  have hwD := hSD hw
  have hpos : 0 < (inverseCayleyFormula w).im := inverseCayley_mapsTo hwD
  have hdens := inverseCayley_area_density
    (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hwD))
  have hdensC : ((|(inverseCayleyRealFDeriv w).det| : ℝ) : ℂ) *
      ((((inverseCayleyFormula w).im ^ 2)⁻¹ : ℝ) : ℂ) =
        (discAreaDensity w : ℂ) := by
    exact_mod_cast (by simpa only [Complex.UnitDisc.coe_mk, one_div] using hdens)
  rw [mul_assoc (discAreaDensity w : ℂ), cayleyBeltrami_product μ ν hwD]
  simp only [Complex.real_smul, G, upperExtension, dite_eq_left hpos, UpperHalfPlane.mk_im]
  rw [← mul_assoc, ← mul_assoc, hdensC]
  ring

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson
