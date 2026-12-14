module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPSourceFourIntegralExpansion
public import Mathlib.Tactic.Ring

/-!
# Polarization of the normalized original source integral

The actual coordinate expansion expresses the full source integral as a
finite first-linear and conjugate-linear contraction in its last two slots.
Four diagonal directions recover the original mixed pair, with its actual
fundamental region and factor twelve over the fifth power of pi retained.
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
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth
local notation "c" => (12 / (Real.pi : ℂ) ^ 5)

/-- The actual normalized full source integral is recovered from four
diagonal last-slot pairs, on the same genuine region and coefficient frame. -/
theorem nativeWeilPeterssonSourceFour_integral_last_polarization
    (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (u v w s : E) :
    let Q := fun x : E => c * ∫ ζ in F, ∫ z : ℍ,
      SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
        (μ ν P F hF x) (μ ν P F hF x) ζ z ∂flatArea ∂flatArea
    c * (∫ ζ in F, ∫ z : ℍ,
      SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
        (μ ν P F hF w) (μ ν P F hF s) ζ z ∂flatArea ∂flatArea) =
      (Q (w + s) - Q (w - s) +
        Complex.I * Q (w + Complex.I • s) - Complex.I * Q (w - Complex.I • s)) / 4 := by
  classical
  dsimp only
  let A (j k l m : I) : ℂ := c * ∫ ζ in F, ∫ z : ℍ,
    SourceKernel.four (μ ν P F hF (Pi.single j 1)) (μ ν P F hF (Pi.single k 1))
      (μ ν P F hF (Pi.single l 1)) (μ ν P F hF (Pi.single m 1)) ζ z ∂flatArea ∂flatArea
  let B (x y : E) : ℂ := c * ∫ ζ in F, ∫ z : ℍ,
    SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
      (μ ν P F hF x) (μ ν P F hF y) ζ z ∂flatArea ∂flatArea
  have hexpand (x y : E) : B x y = ∑ j, ∑ k, ∑ l, ∑ m,
      A j k l m * u j * conj (v k) * x l * conj (y m) := by
    dsimp only [B]
    rw [nativeWeilPeterssonSourceFour_integral_coordinate_expansion
      R hp hg hgenus hΓ hfree hsmooth ν P F hF u v x y]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [A]
    ring
  have hadd₁ (x y z : E) : B (x + y) z = B x z + B y z := by
    simp only [hexpand, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have hadd₂ (x y z : E) : B x (y + z) = B x y + B x z := by
    simp only [hexpand, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  have hsmul₁ (a : ℂ) (x y : E) : B (a • x) y = a * B x y := by
    simp only [hexpand, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hsmul₂ (a : ℂ) (x y : E) : B x (a • y) = conj a * B x y := by
    simp only [hexpand, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hsub (x y : E) : x - y = x + (-1 : ℂ) • y := by
    simp only [neg_one_smul, sub_eq_add_neg]
  change B w s =
    (B (w + s) (w + s) - B (w - s) (w - s) +
      Complex.I * B (w + Complex.I • s) (w + Complex.I • s) -
      Complex.I * B (w - Complex.I • s) (w - Complex.I • s)) / 4
  apply (eq_div_iff (by norm_num : (4 : ℂ) ≠ 0)).2
  rw [hsub w s, hsub w (Complex.I • s)]
  simp only [hadd₁, hadd₂, hsmul₁, hsmul₂, map_neg, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
