module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPMixedHessianLines
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPLoweredDirectionPolarization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPSourceIntegralPolarization
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCoefficientRealMobiusNaturality

/-!
# Assembling the original base source identity from scalar line identities

The actual first variation identifies the lowered expression with the
scalar line Hessians. Their diagonal source identities give every pair
in the first two slots by finite coordinate contraction. The two proved
polarization formulas then give arbitrary last directions. The analytic
scalar line identity remains an explicit intermediate lemma argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "H" => nativeWeilPeterssonLocalCoefficient
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "C4" => nativeWeilPeterssonLoweredContraction
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth
local notation "c" => (12 / (Real.pi : ℂ) ^ 5)

/-- Scalar line source identities yield the unchanged actual base lowered
contraction in all four directions. The analytic line identity is supplied
explicitly, together with the original coefficient and first-variation inputs. -/
theorem nativeWeilPeterssonBaseLoweredContraction_eq_sourceFour_of_line_identity
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hvariation : Unproved.Teichmuller.WeilPeterssonHarmonicIntegralFirstVariation
      R hp hg hgenus hΓ hfree hsmooth)
    (hjets : Unproved.Teichmuller.CanonicalHarmonicEichlerJets.{0})
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F)
    (hline : ∀ (j k : I) (x : E),
      LiZhongQC.dz (fun s : ℂ => LiZhongQC.dzbar (fun z : ℂ => H j k (z • x)) s) 0 =
        c * (∫ ζ in F, ∫ z : ℍ,
          SourceKernel.four (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1))
            (μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single k 1))
            (μ (zeroCoefficient Γ) P₀ F hF₀ x) (μ (zeroCoefficient Γ) P₀ F hF₀ x)
            ζ z ∂flatArea ∂flatArea)) (u v w s : E) :
    C4 u v w s 0 = c * (∫ ζ in F, ∫ z : ℍ,
      SourceKernel.four (μ (zeroCoefficient Γ) P₀ F hF₀ u)
        (μ (zeroCoefficient Γ) P₀ F hF₀ v) (μ (zeroCoefficient Γ) P₀ F hF₀ w)
        (μ (zeroCoefficient Γ) P₀ F hF₀ s) ζ z ∂flatArea ∂flatArea) := by
  classical
  let T (a b x y : E) : ℂ := ∫ ζ in F, ∫ z : ℍ,
    SourceKernel.four (μ (zeroCoefficient Γ) P₀ F hF₀ a)
      (μ (zeroCoefficient Γ) P₀ F hF₀ b) (μ (zeroCoefficient Γ) P₀ F hF₀ x)
      (μ (zeroCoefficient Γ) P₀ F hF₀ y) ζ z ∂flatArea ∂flatArea
  have hbasis (j k : I) (x : E) : T (Pi.single j 1) (Pi.single k 1) x x =
      ∑ l : I, ∑ m : I, T (Pi.single j 1) (Pi.single k 1)
        (Pi.single l 1) (Pi.single m 1) * x l * conj (x m) := by
    have h := nativeWeilPeterssonSourceFour_integral_coordinate_expansion
      R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀
      (Pi.single j 1) (Pi.single k 1) x x
    simpa [T, Pi.single_apply, mul_ite, ite_mul] using h
  have hdiag (x : E) : C4 u v x x 0 = c * T u v x x := by
    rw [nativeWeilPeterssonBaseLoweredContraction_eq_line_mixedHessians
      R hp hg hgenus hΓ hfree hsmooth hWP hvariation hjets]
    simp_rw [hline]
    change (∑ j : I, ∑ k : I,
      u j * conj (v k) * (c * T (Pi.single j 1) (Pi.single k 1) x x)) = c * T u v x x
    have h := nativeWeilPeterssonSourceFour_integral_coordinate_expansion
      R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀ u v x x
    change T u v x x = ∑ j : I, ∑ k : I, ∑ l : I, ∑ m : I,
      T (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) (Pi.single m 1) *
        u j * conj (v k) * x l * conj (x m) at h
    rw [h]
    simp_rw [hbasis]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hsource := nativeWeilPeterssonSourceFour_integral_last_polarization
    R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀ u v w s
  dsimp only at hsource
  calc
    C4 u v w s 0 =
        (C4 u v (w + s) (w + s) 0 - C4 u v (w - s) (w - s) 0 +
          Complex.I * C4 u v (w + Complex.I • s) (w + Complex.I • s) 0 -
          Complex.I * C4 u v (w - Complex.I • s) (w - Complex.I • s) 0) / 4 :=
      nativeWeilPeterssonLoweredContraction_last_polarization
        R hp hg hgenus hΓ hfree hsmooth (basePoint R) u v w s 0
    _ = (c * T u v (w + s) (w + s) - c * T u v (w - s) (w - s) +
          Complex.I * (c * T u v (w + Complex.I • s) (w + Complex.I • s)) -
          Complex.I * (c * T u v (w - Complex.I • s) (w - Complex.I • s))) / 4 := by
      rw [hdiag, hdiag, hdiag, hdiag]
    _ = _ := hsource.symm

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
