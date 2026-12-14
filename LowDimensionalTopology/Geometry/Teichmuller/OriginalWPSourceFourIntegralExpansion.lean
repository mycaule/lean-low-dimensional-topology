module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonFiniteDirections
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonKernelSquareIntegrals

/-!
# Finite coordinate contraction inside the original source integral

Every original coordinate kernel has genuine inner and outer convergence.
The existing pointwise four-direction expansion may therefore be integrated
in the original order, preserving its actual first-linear slot convention.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

private theorem source_integral_four_sum
    {α : Type} [MeasurableSpace α] {n : ℕ}
    (f : Fin n → Fin n → Fin n → Fin n → α → ℂ) (μ : Measure α)
    (hf : ∀ j k l m, Integrable (f j k l m) μ) :
    (∫ x, ∑ j, ∑ k, ∑ l, ∑ m, f j k l m x ∂μ) =
      ∑ j, ∑ k, ∑ l, ∑ m, ∫ x, f j k l m x ∂μ := by
  rw [integral_finsetSum Finset.univ (fun j _ =>
    integrable_finsetSum Finset.univ (fun k _ =>
      integrable_finsetSum Finset.univ (fun l _ =>
        integrable_finsetSum Finset.univ (fun m _ => hf j k l m))))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum Finset.univ (fun k _ =>
    integrable_finsetSum Finset.univ (fun l _ =>
      integrable_finsetSum Finset.univ (fun m _ => hf j k l m)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum Finset.univ (fun l _ =>
    integrable_finsetSum Finset.univ (fun m _ => hf j k l m))]
  apply Finset.sum_congr rfl
  intro l _
  exact integral_finsetSum Finset.univ (fun m _ => hf j k l m)

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth

/-- The full source integral is the finite coordinate contraction of the
same basis integrals; both integrations use their original given order. -/
theorem nativeWeilPeterssonSourceFour_integral_coordinate_expansion
    (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (u v w s : E) :
    (∫ ζ in F, ∫ z : ℍ,
      SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
        (μ ν P F hF w) (μ ν P F hF s) ζ z ∂flatArea ∂flatArea) =
      ∑ j : I, ∑ k : I, ∑ l : I, ∑ m : I,
        (∫ ζ in F, ∫ z : ℍ,
          SourceKernel.four (μ ν P F hF (Pi.single j 1))
            (μ ν P F hF (Pi.single k 1)) (μ ν P F hF (Pi.single l 1))
            (μ ν P F hF (Pi.single m 1)) ζ z ∂flatArea ∂flatArea) *
          u j * conj (v k) * w l * conj (s m) := by
  let A (j k l m : I) : ℍ → ℍ → ℂ :=
    SourceKernel.four (μ ν P F hF (Pi.single j 1))
      (μ ν P F hF (Pi.single k 1)) (μ ν P F hF (Pi.single l 1))
      (μ ν P F hF (Pi.single m 1))
  have hi (j k l m : I) := nativeWeilPetersson_four_integrable
    R hp hg hgenus hΓ hfree hsmooth ν P F hF
    (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) (Pi.single m 1)
  have hrow (ζ : ℍ) :
      (∫ z : ℍ, SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
          (μ ν P F hF w) (μ ν P F hF s) ζ z ∂flatArea) =
        ∑ j : I, ∑ k : I, ∑ l : I, ∑ m : I,
          (∫ z : ℍ, A j k l m ζ z ∂flatArea) * u j * conj (v k) * w l * conj (s m) := by
    calc
      _ = ∫ z : ℍ, ∑ j : I, ∑ k : I, ∑ l : I, ∑ m : I,
          A j k l m ζ z * u j * conj (v k) * w l * conj (s m) ∂flatArea := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => nativeWeilPeterssonSourceFour_coordinate_expansion
          R hp hg hgenus hΓ hfree hsmooth ν P F hF u v w s ζ z
      _ = ∑ j : I, ∑ k : I, ∑ l : I, ∑ m : I,
          ∫ z : ℍ, A j k l m ζ z * u j * conj (v k) * w l * conj (s m) ∂flatArea :=
        source_integral_four_sum _ flatArea (fun j k l m =>
          (((((hi j k l m).1 ζ).mul_const (u j)).mul_const (conj (v k))).mul_const
            (w l)).mul_const (conj (s m)))
      _ = _ := by simp only [integral_mul_const]
  calc
    _ = ∫ ζ in F, ∑ j : I, ∑ k : I, ∑ l : I, ∑ m : I,
        (∫ z : ℍ, A j k l m ζ z ∂flatArea) * u j * conj (v k) * w l * conj (s m) ∂flatArea :=
      integral_congr_ae (Eventually.of_forall hrow)
    _ = ∑ j : I, ∑ k : I, ∑ l : I, ∑ m : I,
        ∫ ζ in F, (∫ z : ℍ, A j k l m ζ z ∂flatArea) *
          u j * conj (v k) * w l * conj (s m) ∂flatArea :=
      source_integral_four_sum _ (flatArea.restrict F) (fun j k l m =>
        (((((hi j k l m).2).mul_const (u j)).mul_const (conj (v k))).mul_const
          (w l)).mul_const (conj (s m)))
    _ = _ := by simp only [A, integral_mul_const]

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
