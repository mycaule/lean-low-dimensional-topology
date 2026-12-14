module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonKernelSquareIntegrals

/-!
# The original three grouped kernels and the full four-direction kernel

The actual bilinear product has the proved fundamental-region exchange.
Its two individually integrable orders and the full source kernel therefore
give the original three groups, including their genuine inner and outer
integrability, with precisely half of the full four-direction integral.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth

/-- The three original grouped products converge in their original order.
The same actual full-four integral has factor twelve when those three
groups have factor twenty-four, for every genuine original region. -/
theorem nativeWeilPetersson_three_groups_integral_eq_half_four
    (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (u v w s : E) :
    let D : ℍ → ℍ → ℂ := fun ζ z =>
      SourceKernel.sesquilinear (μ ν P F hF u) (μ ν P F hF v) ζ z *
          conj (SourceKernel.sesquilinear (μ ν P F hF s) (μ ν P F hF w) ζ z) +
        SourceKernel.bilinear (μ ν P F hF u) (μ ν P F hF w) ζ z *
          conj (SourceKernel.bilinear (μ ν P F hF v) (μ ν P F hF s) ζ z +
            SourceKernel.bilinear (μ ν P F hF s) (μ ν P F hF v) ζ z)
    (∀ᵐ ζ : ℍ ∂flatArea.restrict F, Integrable (D ζ) flatArea) ∧
      IntegrableOn (fun ζ => ∫ z : ℍ, D ζ z ∂flatArea) F flatArea ∧
      (24 / (Real.pi : ℂ) ^ 5) * (∫ ζ in F, ∫ z : ℍ, D ζ z ∂flatArea ∂flatArea) =
        (12 / (Real.pi : ℂ) ^ 5) * (∫ ζ in F, ∫ z : ℍ,
          SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
            (μ ν P F hF w) (μ ν P F hF s) ζ z ∂flatArea ∂flatArea) := by
  let : SFinite flatArea :=
    sfinite_of_absolutelyContinuous GammaMeasurableBeltrami.flat_absolutelyContinuous_hyperbolic
  dsimp only
  let D : ℍ → ℍ → ℂ := fun ζ z =>
    SourceKernel.sesquilinear (μ ν P F hF u) (μ ν P F hF v) ζ z *
        conj (SourceKernel.sesquilinear (μ ν P F hF s) (μ ν P F hF w) ζ z) +
      SourceKernel.bilinear (μ ν P F hF u) (μ ν P F hF w) ζ z *
        conj (SourceKernel.bilinear (μ ν P F hF v) (μ ν P F hF s) ζ z +
          SourceKernel.bilinear (μ ν P F hF s) (μ ν P F hF v) ζ z)
  let A (a b : E) (q : ℍ × ℍ) : ℂ :=
    SourceKernel.bilinear (μ ν P F hF a) (μ ν P F hF b) q.1 q.2 *
      conj (SourceKernel.bilinear (μ ν P F hF v) (μ ν P F hF s) q.1 q.2 +
        SourceKernel.bilinear (μ ν P F hF s) (μ ν P F hF v) q.1 q.2)
  let K : ℍ → ℍ → ℂ := SourceKernel.four
    (μ ν P F hF u) (μ ν P F hF v) (μ ν P F hF w) (μ ν P F hF s)
  let c : ℂ := 1 / 2
  have hD (ζ z : ℍ) : D ζ z = c * (K ζ z + A u w (ζ, z) - A w u (ζ, z)) := by
    dsimp only [D, K, A, c, SourceKernel.four]
    ring
  have hA := nativeWeilPetersson_bilinear_product_integrable
    R hp hg hgenus hΓ hfree hsmooth ν P F hF u v w s
  have hA' := nativeWeilPetersson_bilinear_product_integrable
    R hp hg hgenus hΓ hfree hsmooth ν P F hF w v u s
  change Integrable (A u w) ((flatArea.restrict F).prod flatArea) at hA
  change Integrable (A w u) ((flatArea.restrict F).prod flatArea) at hA'
  have hK := nativeWeilPetersson_four_integrable R hp hg hgenus hΓ hfree hsmooth
    ν P F hF u v w s
  change (∀ ζ : ℍ, Integrable (K ζ) flatArea) ∧
    IntegrableOn (fun ζ => ∫ z : ℍ, K ζ z ∂flatArea) F flatArea at hK
  have hinner : ∀ᵐ ζ : ℍ ∂flatArea.restrict F, Integrable (D ζ) flatArea := by
    filter_upwards [hA.prod_right_ae, hA'.prod_right_ae] with ζ hζ hζ'
    exact ((((hK.1 ζ).add hζ).sub hζ').const_mul c).congr
      (Eventually.of_forall fun z => (hD ζ z).symm)
  have hrow : (fun ζ => ∫ z : ℍ, D ζ z ∂flatArea) =ᵐ[flatArea.restrict F]
      fun ζ => c * ((∫ z : ℍ, K ζ z ∂flatArea) +
        (∫ z : ℍ, A u w (ζ, z) ∂flatArea) - ∫ z : ℍ, A w u (ζ, z) ∂flatArea) := by
    filter_upwards [hA.prod_right_ae, hA'.prod_right_ae] with ζ hζ hζ'
    simp_rw [hD]
    have hsub := integral_sub ((hK.1 ζ).add hζ) hζ'
    have hadd := integral_add (hK.1 ζ) hζ
    simp only [Pi.add_apply] at hsub hadd
    rw [integral_const_mul, hsub, hadd]
  have houter : IntegrableOn (fun ζ => ∫ z : ℍ, D ζ z ∂flatArea) F flatArea :=
    ((((hK.2.add hA.integral_prod_left).sub hA'.integral_prod_left).const_mul c).congr
      hrow.symm)
  have hIntegral : (∫ ζ in F, ∫ z : ℍ, D ζ z ∂flatArea ∂flatArea) =
      c * ((∫ ζ in F, ∫ z : ℍ, K ζ z ∂flatArea ∂flatArea) +
        (∫ ζ in F, ∫ z : ℍ, A u w (ζ, z) ∂flatArea ∂flatArea) -
          ∫ ζ in F, ∫ z : ℍ, A w u (ζ, z) ∂flatArea ∂flatArea) := by
    have hsub := integral_sub (hK.2.add hA.integral_prod_left) hA'.integral_prod_left
    have hadd := integral_add hK.2 hA.integral_prod_left
    simp only [Pi.add_apply] at hsub hadd
    rw [integral_congr_ae hrow, integral_const_mul, hsub, hadd]
  have hswap (ζ z : ℍ) : A u w (z, ζ) = A w u (ζ, z) := by
    dsimp only [A]
    rw [nativeWeilPetersson_bilinear_transpose
      R hp hg hgenus hΓ hfree hsmooth ν P F hF u w z ζ,
      nativeWeilPetersson_bilinear_transpose
        R hp hg hgenus hΓ hfree hsmooth ν P F hF v s z ζ,
      nativeWeilPetersson_bilinear_transpose
        R hp hg hgenus hΓ hfree hsmooth ν P F hF s v z ζ,
      add_comm]
  have hexchange : (∫ ζ in F, ∫ z : ℍ, A u w (ζ, z) ∂flatArea ∂flatArea) =
      ∫ ζ in F, ∫ z : ℍ, A w u (ζ, z) ∂flatArea ∂flatArea := by
    calc
      _ = ∫ ζ in F, ∫ z : ℍ, A u w (z, ζ) ∂flatArea ∂flatArea :=
        nativeWeilPetersson_bilinear_product_domain_exchange
          R hp hg hgenus hΓ hfree hsmooth ν P F hF u v w s
      _ = _ := integral_congr_ae (Eventually.of_forall fun ζ =>
        integral_congr_ae (Eventually.of_forall fun z => hswap ζ z))
  refine ⟨hinner, houter, ?_⟩
  change (24 / (Real.pi : ℂ) ^ 5) * (∫ ζ in F, ∫ z : ℍ, D ζ z ∂flatArea ∂flatArea) =
    (12 / (Real.pi : ℂ) ^ 5) * (∫ ζ in F, ∫ z : ℍ, K ζ z ∂flatArea ∂flatArea)
  rw [hIntegral, hexchange]
  dsimp only [c]
  ring

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
