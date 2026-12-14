module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonKernelSquareIntegrals

/-!
# The upper-first product order of the original second mixed pairing

Conjugating the existing ordered product with its two coefficient pairs
exchanged removes the upper cut first on the same inserted-point cylinder.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

private theorem upperFirst_conjugate_product_integral {A : Type*} [MeasurableSpace A]
    (cylinderMeasure : Measure A) (f g : A → ℂ) :
    (∫ q, f q * conj (g q) ∂cylinderMeasure) = conj (∫ q, g q * conj (f q) ∂cylinderMeasure) := by
  calc
    _ = ∫ q, conj (g q * conj (f q)) ∂cylinderMeasure := by
      apply integral_congr_ae
      exact Eventually.of_forall fun q => by
        simp only [map_mul, Complex.conj_conj]
        exact mul_comm _ _
    _ = _ := integral_conj

private theorem upperFirst_conjugate_product_integrable {A : Type*} [MeasurableSpace A]
    (cylinderMeasure : Measure A) (f g : A → ℂ) (h : Integrable (fun q => g q * conj (f q)) cylinderMeasure) :
    Integrable (fun q => f q * conj (g q)) cylinderMeasure := by
  have hc := Complex.conjCLE.toContinuousLinearMap.integrable_comp h
  refine hc.congr (Eventually.of_forall fun q => ?_)
  change conj (g q * conj (f q)) = f q * conj (g q)
  simp only [map_mul, Complex.conj_conj]
  exact mul_comm _ _

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth

/-- The original inner exclusion removes the upper cut first, with the
positive lower cut fixed. The outer lower cut is then removed on the same
given fundamental-region cylinder. -/
theorem nativeWeilPetersson_second_upper_first_invariant_ordered_tendsto
    (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (u v w s : E) :
    let A : E → E → ℍ × ℍ → ℂ := fun a b q =>
      SourceKernel.bilinear (μ ν P F hF a) (μ ν P F hF b) q.1 q.2
    let cut : E → E → ℝ → ℍ × ℍ → ℂ := fun a b e q =>
      SourceKernel.invariantBilinear (μ ν P F hF a) (μ ν P F hF b) e q.1 q.2
    let cylinderMeasure := (flatArea.restrict F).prod flatArea
    (∀ (e t : ℝ), 0 < e → e < 1 / 16 → 0 < t → t < 1 / 16 →
      Integrable (fun q : ℍ × ℍ => cut u w t q * conj (cut v s e q)) cylinderMeasure) ∧
    (∀ e : ℝ, 0 < e → e < 1 / 16 →
      Integrable (fun q : ℍ × ℍ => A u w q * conj (cut v s e q)) cylinderMeasure ∧
      Tendsto (fun t : ℝ => ∫ q : ℍ × ℍ, cut u w t q * conj (cut v s e q) ∂cylinderMeasure)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ q : ℍ × ℍ, A u w q * conj (cut v s e q) ∂cylinderMeasure))) ∧
    Tendsto (fun e : ℝ => ∫ q : ℍ × ℍ, A u w q * conj (cut v s e q) ∂cylinderMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ q : ℍ × ℍ, A u w q * conj (A v s q) ∂cylinderMeasure)) ∧
    (Filter.limUnder (𝓝[>] (0 : ℝ)) fun e : ℝ =>
      Filter.limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ =>
        ∫ q : ℍ × ℍ, cut u w t q * conj (cut v s e q) ∂cylinderMeasure) =
      ∫ q : ℍ × ℍ, A u w q * conj (A v s q) ∂cylinderMeasure := by
  let := C
  let A : E → E → ℍ × ℍ → ℂ := fun a b q =>
    SourceKernel.bilinear (μ ν P F hF a) (μ ν P F hF b) q.1 q.2
  let cut : E → E → ℝ → ℍ × ℍ → ℂ := fun a b e q =>
    SourceKernel.invariantBilinear (μ ν P F hF a) (μ ν P F hF b) e q.1 q.2
  let cylinderMeasure := (flatArea.restrict F).prod flatArea
  have h := nativeWeilPetersson_invariant_bilinear_product_ordered_tendsto
    R hp hg hgenus hΓ hfree hsmooth ν P F hF v u s w false
  dsimp only [Bool.false_eq_true, ↓reduceIte, id_eq] at h
  have hfinite (e t : ℝ) (he : 0 < e) (he16 : e < 1 / 16)
      (ht : 0 < t) (ht16 : t < 1 / 16) :
      Integrable (fun q : ℍ × ℍ => cut u w t q * conj (cut v s e q)) cylinderMeasure :=
    upperFirst_conjugate_product_integrable cylinderMeasure (cut u w t) (cut v s e)
      (h.1 e t he he16 ht ht16)
  have hinner (e : ℝ) (he : 0 < e) (he16 : e < 1 / 16) :
      Integrable (fun q : ℍ × ℍ => A u w q * conj (cut v s e q)) cylinderMeasure ∧
      Tendsto (fun t : ℝ => ∫ q : ℍ × ℍ, cut u w t q * conj (cut v s e q) ∂cylinderMeasure)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ q : ℍ × ℍ, A u w q * conj (cut v s e q) ∂cylinderMeasure)) := by
    refine ⟨upperFirst_conjugate_product_integrable cylinderMeasure (A u w) (cut v s e)
      (h.2.1 e he he16).1, ?_⟩
    have ht := (Complex.continuous_conj.tendsto _).comp (h.2.1 e he he16).2
    simpa only [Function.comp_def, ← upperFirst_conjugate_product_integral,
      Bool.false_eq_true, ↓reduceIte, id_eq, A, cut, cylinderMeasure] using ht
  have houter : Tendsto (fun e : ℝ => ∫ q : ℍ × ℍ, A u w q * conj (cut v s e q) ∂cylinderMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ q : ℍ × ℍ, A u w q * conj (A v s q) ∂cylinderMeasure)) := by
    have ht := (Complex.continuous_conj.tendsto _).comp h.2.2.1
    simpa only [Function.comp_def, ← upperFirst_conjugate_product_integral,
      Bool.false_eq_true, ↓reduceIte, id_eq, A, cut, cylinderMeasure] using ht
  have heq : (fun e : ℝ =>
      Filter.limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ =>
        ∫ q : ℍ × ℍ, cut u w t q * conj (cut v s e q) ∂cylinderMeasure) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun e : ℝ => ∫ q : ℍ × ℍ, A u w q * conj (cut v s e q) ∂cylinderMeasure) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with e he
    exact (hinner e he.1 he.2).2.limUnder_eq
  exact ⟨hfinite, hinner, houter, (houter.congr' heq.symm).limUnder_eq⟩

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
