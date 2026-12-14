module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscNonzero
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonHarmonicLocalCoefficients

/-! # The original finite Bers coefficient family as the source WP pairing

The existing harmonic family gives exactly the original inverse-coordinate
directions. The nonzero comparison therefore applies with the same actual
coefficient, original harmonic frame, deformed reference, and genuine
fundamental region. This identity asserts no parameter regularity and does
not change the chosen representatives of the compatible frame directions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "L" => weightedLinearBersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hp
local notation "N" => nativeWeilPeterssonHarmonicParameter
  (Γ := Γ) (p := p) (g := g) R hp hg hgenus hΓ
local notation "μ" => fun j : I => NativeHarmonicBeltrami.ofQuadratic (Γ := Γ) R p hp
  (nativeWeilPeterssonHarmonicFrame (Γ := Γ) R hp hg hgenus hΓ j)
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree hsmooth

/-- The actual finite Bers family equals the source pairing for any
representative of its actual Cayley coefficient. Both source slots are
the original compatible harmonic frame directions. -/
theorem nativeWeilPeterssonLocalCoefficient_harmonicFamily_eq_gGamma_of_ae
    (t : I → ℂ) (ht : ‖(L).symm t‖ < 1 / 2)
    (P : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (N t ht)).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (κ : ℂ → ℂ)
    (hκae : nativeCayleyCoefficient (N t ht) =ᵐ[volume.restrict LiZhongQC.unitDisc] κ)
    (j k : I) :
    coeff (basePoint R) j k t =
      TakhtajanTeo.gGamma (DiskPoincare.liftedDiscGroup Γ)
        (cayleyBeltrami (μ j).val) (cayleyBeltrami (μ k).val) κ := by
  exact (nativeWeilPeterssonLocalCoefficient_harmonicFamily
    R hp hg hgenus hΓ hfree hsmooth t ht P F hF j k).1.trans
      (gGamma_cayley_eq_nativeHarmonicPairing R hp hgenus hΓ (N t ht) P F hF
        hfree κ hκae (μ j) (μ k)).symm

/-- In particular, the unchanged local coefficient family is the original
source gGamma at the actual Cayley coefficient of the same native harmonic
parameter. No representative or regularity premise is added. -/
theorem nativeWeilPeterssonLocalCoefficient_harmonicFamily_eq_gGamma
    (t : I → ℂ) (ht : ‖(L).symm t‖ < 1 / 2)
    (P : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (N t ht)).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (j k : I) :
    coeff (basePoint R) j k t =
      TakhtajanTeo.gGamma (DiskPoincare.liftedDiscGroup Γ)
        (cayleyBeltrami (μ j).val) (cayleyBeltrami (μ k).val)
        (nativeCayleyCoefficient (N t ht)) :=
  nativeWeilPeterssonLocalCoefficient_harmonicFamily_eq_gGamma_of_ae
    R hp hg hgenus hΓ hfree hsmooth t ht P F hF
    (nativeCayleyCoefficient (N t ht)) Filter.EventuallyEq.rfl j k

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
