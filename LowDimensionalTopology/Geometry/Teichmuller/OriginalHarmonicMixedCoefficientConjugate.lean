module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedCoefficientSource
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCoefficientMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Conjugation of the actual mixed coefficient integral

The actual coefficient matrix is Hermitian. Its existing local smoothness
input permits the two real second derivatives on a fixed complex line to
commute. Conjugating the genuine coefficient integral then places its
fundamental-region restriction at the conjugated coefficient variable.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter MeasureTheory Topology
open scoped ComplexConjugate UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami LiZhongQC WeilPetersson HarmonicFirstVariation

private theorem scalar_dzbar_conjugate (f : ℂ → ℂ) (x : ℂ) :
    dzbar (fun s : ℂ => conj (f s)) x = conj (dz f x) := by
  have hconj (v : ℂ) : fderiv ℝ (fun s => conj (f s)) x v = conj (fderiv ℝ f x v) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using
      congrArg (fun A : ℂ →L[ℝ] ℂ => A v) (Complex.conjCLE.comp_fderiv (f := f) (x := x))
  unfold dzbar dz
  rw [hconj, hconj]
  simp only [map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
  ring

private theorem scalar_mixed_conjugate_of_contDiffAt
    {f : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) :
    conj (dz (fun s : ℂ => dzbar f s) x) =
      dz (fun s : ℂ => dzbar (fun u : ℂ => conj (f u)) s) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let L := fderiv ℝ (fderiv ℝ f) x
  have hA : DifferentiableAt ℝ (fun s : ℂ => fderiv ℝ f s 1) x :=
    hdf.clm_apply (differentiableAt_const (1 : ℂ))
  have hB : DifferentiableAt ℝ (fun s : ℂ => fderiv ℝ f s Complex.I) x :=
    hdf.clm_apply (differentiableAt_const Complex.I)
  have heval (v w : ℂ) :
      fderiv ℝ (fun s : ℂ => fderiv ℝ f s w) x v = L v w := by
    rw [fderiv_clm_apply hdf (differentiableAt_const w)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, L]
  have hplus (v : ℂ) : fderiv ℝ (dzbar f) x v = (L v 1 + Complex.I * L v Complex.I) / 2 := by
    change fderiv ℝ (fun s : ℂ =>
      (fderiv ℝ f s 1 + Complex.I * fderiv ℝ f s Complex.I) / 2) x v = _
    simp only [div_eq_mul_inv]
    rw [fderiv_mul_const (hA.fun_add (hB.const_mul Complex.I)) _,
      fderiv_fun_add hA (hB.const_mul Complex.I), fderiv_const_mul hB Complex.I]
    simp only [smul_apply, add_apply,
      smul_eq_mul, heval]
    ring
  have hminus (v : ℂ) : fderiv ℝ (dz f) x v = (L v 1 - Complex.I * L v Complex.I) / 2 := by
    change fderiv ℝ (fun s : ℂ =>
      (fderiv ℝ f s 1 - Complex.I * fderiv ℝ f s Complex.I) / 2) x v = _
    simp only [div_eq_mul_inv]
    rw [fderiv_mul_const (hA.fun_sub (hB.const_mul Complex.I)) _,
      fderiv_fun_sub hA (hB.const_mul Complex.I), fderiv_const_mul hB Complex.I]
    simp only [smul_apply, sub_apply,
      smul_eq_mul, heval]
    ring
  have hsym : L Complex.I 1 = L 1 Complex.I :=
    (hf.isSymmSndFDerivAt (by simp)).eq Complex.I 1
  have hcomm : dz (fun s : ℂ => dzbar f s) x = dzbar (fun s : ℂ => dz f s) x := by
    change (fderiv ℝ (dzbar f) x 1 - Complex.I * fderiv ℝ (dzbar f) x Complex.I) / 2 =
      (fderiv ℝ (dz f) x 1 + Complex.I * fderiv ℝ (dz f) x Complex.I) / 2
    rw [hplus, hplus, hminus, hminus, hsym]
    ring
  have hconj (g : ℂ → ℂ) : dz (fun s : ℂ => conj (g s)) x = conj (dzbar g x) := by
    have h := scalar_dzbar_conjugate (fun s : ℂ => conj (g s)) x
    simpa only [Complex.conj_conj] using (congrArg conj h).symm
  have heq : (fun s : ℂ => dzbar (fun u : ℂ => conj (f u)) s) =
      fun s : ℂ => conj (dz f s) := funext (scalar_dzbar_conjugate f)
  rw [heq, hconj (dz f), hcomm]

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ)
    (hfree : ActsFreely Γ) (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "q" => nativeWeilPeterssonHarmonicFrame R hp hg hgenus hΓ
local notation "h" => nativeWeilPeterssonLocalCoefficient
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth

/-- Conjugation of the original mixed line Hessian exchanges the two actual
coefficient slots. Its real second-derivative interchange uses the existing
local smoothness input explicitly. -/
theorem nativeWeilPeterssonLocalCoefficient_line_mixed_conj
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth) (j k : I) (v : E) :
    conj (dz (fun s : ℂ => dzbar (fun u : ℂ => h j k (u • v)) s) 0) =
      dz (fun s : ℂ => dzbar (fun u : ℂ => h k j (u • v)) s) 0 := by
  let := canonicalComplexChartedSpace R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
  have h0 : (0 : E) ∈ (chart (basePoint R)).target := by
    have ht := (chart (basePoint R)).map_source (mem_chart_source E (basePoint R))
    simpa only [nativeWeilPeterssonCoordinateChart_coe, bersCoordinates_basePoint] using ht
  have hF : ContDiffAt ℝ ∞ (h j k) 0 :=
    (hWP (basePoint R) j k).contDiffAt ((chart (basePoint R)).open_target.mem_nhds h0)
  have hline : ContDiffAt ℝ 2 (fun s : ℂ => h j k (s • v)) 0 := by
    have hlin : ContDiffAt ℝ 2 (fun s : ℂ => s • v) 0 :=
      (contDiff_id.smul_const v).contDiffAt
    have hF' : ContDiffAt ℝ 2 (h j k) ((0 : ℂ) • v) := by
      simpa only [zero_smul] using hF.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
    exact hF'.comp 0 hlin
  have heq : (fun u : ℂ => h k j (u • v)) = fun u : ℂ => conj (h j k (u • v)) := by
    funext u
    exact (nativeWeilPeterssonLocalCoefficient_conj
      R hp hg hgenus hΓ hfree hsmooth (basePoint R) j k (u • v)).symm
  rw [heq]
  exact scalar_mixed_conjugate_of_contDiffAt hline

/-- The same original coefficient is integrated with the fundamental region
at the conjugated coefficient variable. The raw three-term kernel is kept
conjugated with its arguments interchanged, retaining its nested PV order. -/
theorem nativeWeilPeterssonLocalCoefficient_line_mixed_conjugate_integral
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F)
    (hcompact : IsCompact (closure F)) (j k : I) (v : E) :
    let Q := ∑ i, conj (v i) • q i
    let T := fun ξ η : ℍ => harmonicPlane R p (q j) η *
      conj (canonicalMixedKernelThreeTerms R p Q ξ η)
    (∀ᵐ ξ : ℍ ∂flatArea.restrict F, Integrable (T ξ) flatArea) ∧
      IntegrableOn (fun ξ : ℍ => conj (harmonicPlane R p (q k) ξ) *
        ∫ η : ℍ, T ξ η ∂flatArea) F flatArea ∧
      dz (fun s : ℂ => dzbar (fun u : ℂ => h j k (u • v)) s) 0 =
        (24 / (Real.pi : ℂ) ^ 3) * ∫ ξ in F, conj (harmonicPlane R p (q k) ξ) *
          (∫ η : ℍ, T ξ η ∂flatArea) ∂flatArea := by
  classical
  dsimp only
  let Q := ∑ i, conj (v i) • q i
  let U := fun ξ η : ℍ => conj (harmonicPlane R p (q j) η) *
    canonicalMixedKernelThreeTerms R p Q ξ η
  let T := fun ξ η : ℍ => harmonicPlane R p (q j) η *
    conj (canonicalMixedKernelThreeTerms R p Q ξ η)
  obtain ⟨hinner, houter, hmetric⟩ :=
    nativeWeilPeterssonLocalCoefficient_line_mixed_three_term_integral
      R hp hg hgenus hΓ hfree hsmooth hcomm P₀ F hF hcompact k j v
  have hTU (ξ η : ℍ) : T ξ η = conj (U ξ η) := by
    simp only [T, U, map_mul, Complex.conj_conj]
  have hinnerEq (ξ : ℍ) :
      (∫ η : ℍ, T ξ η ∂flatArea) = conj (∫ η : ℍ, U ξ η ∂flatArea) := by
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall (hTU ξ))
  have houterEq (ξ : ℍ) :
      conj (harmonicPlane R p (q k) ξ * ∫ η : ℍ, U ξ η ∂flatArea) =
        conj (harmonicPlane R p (q k) ξ) * ∫ η : ℍ, T ξ η ∂flatArea := by
    rw [map_mul, hinnerEq]
  have hTinner : ∀ᵐ ξ : ℍ ∂flatArea.restrict F, Integrable (T ξ) flatArea := by
    filter_upwards [hinner] with ξ hξ
    apply (Complex.conjCLE.toContinuousLinearMap.integrable_comp hξ).congr
    exact Eventually.of_forall (fun η => (hTU ξ η).symm)
  have hTouter : IntegrableOn
      (fun ξ : ℍ => conj (harmonicPlane R p (q k) ξ) * ∫ η : ℍ, T ξ η ∂flatArea) F flatArea :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp houter).congr
      (Eventually.of_forall houterEq)
  have hIntegral : conj (∫ ξ in F, harmonicPlane R p (q k) ξ *
      (∫ η : ℍ, U ξ η ∂flatArea) ∂flatArea) =
      ∫ ξ in F, conj (harmonicPlane R p (q k) ξ) *
        (∫ η : ℍ, T ξ η ∂flatArea) ∂flatArea := by
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall houterEq)
  refine ⟨hTinner, hTouter, ?_⟩
  calc
    dz (fun s : ℂ => dzbar (fun u : ℂ => h j k (u • v)) s) 0 =
        conj (dz (fun s : ℂ => dzbar (fun u : ℂ => h k j (u • v)) s) 0) :=
      (nativeWeilPeterssonLocalCoefficient_line_mixed_conj
        R hp hg hgenus hΓ hfree hsmooth hWP k j v).symm
    _ = conj ((24 / (Real.pi : ℂ) ^ 3) * ∫ ξ in F, harmonicPlane R p (q k) ξ *
          (∫ η : ℍ, U ξ η ∂flatArea) ∂flatArea) := congrArg conj hmetric
    _ = (24 / (Real.pi : ℂ) ^ 3) * ∫ ξ in F, conj (harmonicPlane R p (q k) ξ) *
          (∫ η : ℍ, T ξ η ∂flatArea) ∂flatArea := by
      rw [map_mul, hIntegral]
      simp only [map_div₀, map_ofNat, map_pow, Complex.conj_ofReal]

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
