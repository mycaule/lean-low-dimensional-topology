module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantRawConjugation

/-!
# The original first-region third term at finite invariant exclusions

The existing positive-cut joint integral representation permits a genuine
finite-cut transpose by swapping its two coefficient variables. Combining
that identity with the original coefficient-role conjugation gives the
third-term product on the same given region. No singular limit is exchanged.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

open Surfaces LiZhongQC GammaMeasurableBeltrami

private theorem third_square_swap (a b : ℂ) : cauchySquare a b = cauchySquare b a := by
  unfold cauchySquare
  congr 1
  ring

private theorem third_cross_norm_symm (a b : ℍ) :
    ‖cauchySquare a (conj (b : ℂ))‖ = ‖cauchySquare b (conj (a : ℂ))‖ := by
  have hc : cauchySquare a (conj (b : ℂ)) =
      conj (cauchySquare b (conj (a : ℂ))) := by
    simp only [cauchySquare, map_div₀, map_one, map_pow, map_sub, Complex.conj_conj]
    congr 1
    ring
  exact (congrArg norm hc).trans (Complex.norm_conj _)

/-- The invariant exclusion and the same-half kernel are symmetric in the
same two upper variables, with the same exclusion parameter. -/
theorem invariantFourSameHalfKernel_symm (e : ℝ) (a b : ℍ) :
    invariantFourSameHalfKernel e a b = invariantFourSameHalfKernel e b a := by
  unfold invariantFourSameHalfKernel
  rw [third_square_swap (a : ℂ) (b : ℂ), third_cross_norm_symm a b]

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (p : ℍ → X) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

include hp in
/-- The positive-cut pairing transposes both coefficient roles and fixed
points. The existing joint absolute representation justifies the actual
two-variable swap; no principal-value limit is used. -/
theorem invariantBilinear_ofQuadratic_transpose
    (u w : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e : ℝ) (he : 0 < e) (ζ z : ℍ) :
    invariantBilinear (NativeHarmonicBeltrami.coefficient R p u)
        (NativeHarmonicBeltrami.coefficient R p w) e ζ z =
      invariantBilinear (NativeHarmonicBeltrami.coefficient R p w)
        (NativeHarmonicBeltrami.coefficient R p u) e z ζ := by
  let f := invariantFourTwoIntegrand (NativeHarmonicBeltrami.coefficient R p w)
    (NativeHarmonicBeltrami.coefficient R p u) e z ζ
  calc
    _ = ∫ a : ℍ × ℍ, invariantFourTwoIntegrand
        (NativeHarmonicBeltrami.coefficient R p u)
        (NativeHarmonicBeltrami.coefficient R p w) e ζ z a ∂(flatArea.prod flatArea) :=
      (invariantFourTwoIntegrand_ofQuadratic_integral R p hp u w e he ζ z).symm
    _ = ∫ a : ℍ × ℍ, f (Prod.swap a) ∂(flatArea.prod flatArea) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun a => by
        change invariantFourTwoIntegrand _ _ e ζ z a =
          invariantFourTwoIntegrand _ _ e z ζ (a.2, a.1)
        simp only [invariantFourTwoIntegrand, invariantFourTwoValue]
        rw [invariantFourSameHalfKernel_symm e a.2 a.1]
        ac_rfl
    _ = ∫ a : ℍ × ℍ, f a ∂(flatArea.prod flatArea) :=
      (Measure.measurePreserving_swap (μ := flatArea) (ν := flatArea)).integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding f
    _ = _ := invariantFourTwoIntegrand_ofQuadratic_integral R p hp w u e he z ζ

include hp hF in
/-- The original first coefficient remains in its given region. The third
term retains both original positive cuts and exchanges the upper pairing's
two coefficient roles by the proved finite-cut transpose. -/
theorem harmonicInvariantRawBThird_first_region_integral_eq_cut_product
    (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    IntegrableOn (harmonicInvariantRawBFour R p e t u v w s true)
        {a : (ℍ × ℍ) × (ℍ × ℍ) | a.1.1 ∈ F}
        ((flatArea.prod flatArea).prod (flatArea.prod flatArea)) ∧
      (Real.pi : ℂ) ^ 2 *
        (∫ a in {a : (ℍ × ℍ) × (ℍ × ℍ) | a.1.1 ∈ F},
          harmonicInvariantRawBFour R p e t u v w s true a
          ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) =
        ∫ ζ in F, ∫ z : ℍ,
          invariantBilinear (NativeHarmonicBeltrami.coefficient R p w)
            (NativeHarmonicBeltrami.coefficient R p u) e ζ z *
          conj (invariantBilinear (NativeHarmonicBeltrami.coefficient R p v)
            (NativeHarmonicBeltrami.coefficient R p s) t ζ z) ∂flatArea ∂flatArea := by
  have hrole := harmonicInvariantRawBFour_first_region_conjugate
    R p hp P F hF e t he ht u v w s true
  have hproduct := harmonicInvariantRawBFour_integral_eq_cut_product
    R p hp P F hF t e ht he v u s w true
  refine ⟨hrole.1, ?_⟩
  calc
    _ = (Real.pi : ℂ) ^ 2 *
        conj (∫ a in {a : (ℍ × ℍ) × (ℍ × ℍ) | a.1.2 ∈ F},
          harmonicInvariantRawBFour R p t e v u s w true a
          ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) :=
      congrArg (fun z : ℂ => (Real.pi : ℂ) ^ 2 * z) hrole.2
    _ = conj ((Real.pi : ℂ) ^ 2 *
        ∫ a in {a : (ℍ × ℍ) × (ℍ × ℍ) | a.1.2 ∈ F},
          harmonicInvariantRawBFour R p t e v u s w true a
          ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) := by
      simp only [map_mul, map_pow, Complex.conj_ofReal]
    _ = conj (∫ ζ in F, ∫ z : ℍ,
        invariantBilinear (NativeHarmonicBeltrami.coefficient R p v)
          (NativeHarmonicBeltrami.coefficient R p s) t ζ z *
        conj (invariantBilinear (NativeHarmonicBeltrami.coefficient R p u)
          (NativeHarmonicBeltrami.coefficient R p w) e z ζ) ∂flatArea ∂flatArea) := by
      apply congrArg conj
      simpa only [↓reduceIte] using hproduct.2
    _ = _ := by
      rw [← integral_conj]
      apply integral_congr_ae
      refine Eventually.of_forall fun ζ => ?_
      dsimp only
      rw [← integral_conj]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        simp only [map_mul, Complex.conj_conj]
        rw [invariantBilinear_ofQuadratic_transpose R p hp u w e he z ζ]
        exact mul_comm _ _

include hp hF in
/-- The original second coefficient cylinder gives the third product with
both fixed anchors retained and the two lower coefficient roles exchanged
by the proved finite transpose. -/
theorem harmonicInvariantRawBThird_second_region_integral_eq_cut_product
    (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    IntegrableOn (harmonicInvariantRawBFour R p e t u v w s true)
        {a : (ℍ × ℍ) × (ℍ × ℍ) | a.1.2 ∈ F}
        ((flatArea.prod flatArea).prod (flatArea.prod flatArea)) ∧
      (Real.pi : ℂ) ^ 2 *
        (∫ a in {a : (ℍ × ℍ) × (ℍ × ℍ) | a.1.2 ∈ F},
          harmonicInvariantRawBFour R p e t u v w s true a
          ∂((flatArea.prod flatArea).prod (flatArea.prod flatArea))) =
        ∫ ζ in F, ∫ z : ℍ,
          invariantBilinear (NativeHarmonicBeltrami.coefficient R p u)
            (NativeHarmonicBeltrami.coefficient R p w) e ζ z *
          conj (invariantBilinear (NativeHarmonicBeltrami.coefficient R p s)
            (NativeHarmonicBeltrami.coefficient R p v) t ζ z) ∂flatArea ∂flatArea := by
  have h := harmonicInvariantRawBFour_integral_eq_cut_product
    R p hp P F hF e t he ht u v w s true
  refine ⟨h.1, h.2.trans ?_⟩
  apply integral_congr_ae
  refine Eventually.of_forall fun ζ => ?_
  dsimp only
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    simp only [↓reduceIte]
    rw [invariantBilinear_ofQuadratic_transpose R p hp v s t ht z ζ]

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel
