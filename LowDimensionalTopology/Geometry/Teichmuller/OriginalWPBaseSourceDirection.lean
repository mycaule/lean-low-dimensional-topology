module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPBaseSourceFrame
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonPVLinearDirections
public import Mathlib.Tactic.Ring

/-!
# The actual base source direction of an original scalar harmonic line

The quadratic differential with conjugated coordinate weights has the
literal harmonic coefficient of that line. The chosen native source
direction has this coefficient almost everywhere, by its established
coordinate expansion and the original base harmonic frame identity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson
open HarmonicFirstVariation QuadraticBergman LiZhongQC

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "q" => nativeWeilPeterssonHarmonicFrame R hp hg hgenus hΓ
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth

private theorem base_direction_harmonicPlane_sum (w : E) (z : ℍ) :
    harmonicPlane R p (∑ j : I, conj (w j) • q j) z =
      ∑ j : I, w j * harmonicPlane R p (q j) z := by
  classical
  simp only [harmonicPlane, uniformizedQuadratic, utm_liftQD,
    Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, map_sum, map_mul, Complex.conj_conj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual chosen source direction at zero is the literal coefficient
of the original scalar harmonic line almost everywhere in Euclidean area. -/
theorem nativeWeilPeterssonSourceDirection_zeroCoefficient_line_ae
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F) (w : E) :
    μ (zeroCoefficient Γ) P₀ F hF₀ w =ᵐ[flatArea]
      fun z : ℍ => harmonicPlane R p (∑ j : I, conj (w j) • q j) z := by
  classical
  have hsum := nativeWeilPeterssonSourceDirection_finset_ae
    R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F hF₀ w
  have hbasis : ∀ᵐ z : ℍ ∂flatArea, ∀ j : I,
      μ (zeroCoefficient Γ) P₀ F hF₀ (Pi.single j 1) z = harmonicPlane R p (q j) z := by
    rw [ae_all_iff]
    intro j
    exact nativeWeilPeterssonSourceDirection_zeroCoefficient_frame_ae
      R hp hg hgenus hΓ hfree hsmooth P F hF P₀ hF₀ j
  filter_upwards [hsum, hbasis] with z hz hbasis
  rw [hz, base_direction_harmonicPlane_sum R hp hg hgenus hΓ w z]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun a : ℂ => w j * a) (hbasis j))

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
