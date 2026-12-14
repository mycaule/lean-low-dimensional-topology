module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicDiscReproduction
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscPeterssonPairing

/-! # The actual source WP family at each original deformed origin

The source normalized solution is the identity at zero, and its literal
projector fixes the actual compact-surface harmonic directions. Thus each
original moving coefficient is source gGamma at the origin of the same
deformed reference, without identifying different moving coordinate families.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

open Surfaces WeilPetersson Hyperbolic

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map realSLMobius)) (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (hΓ : LiZhongQC.IsFuchsian Γ) (F : Set ℍ)
    (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

include hp hΓ hF in
/-- At its actual zero solution, the source finite-type WP family is the
original first-linear harmonic pairing with the same coefficients. -/
theorem gGamma_zero_cayley_coefficient_eq_pairing
    (q r : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    TakhtajanTeo.gGamma (DiskPoincare.liftedDiscGroup Γ)
        (cayleyBeltrami (coefficient R p q)) (cayleyBeltrami (coefficient R p r)) 0 =
      beltramiPairing F (coefficient R p q) (coefficient R p r) := by
  rw [TakhtajanTeo.gGamma_zero_eq_innerGamma (DiskPoincare.liftedDiscGroup Γ)
    (fun _ hz => harmonicProjD_cayleyBeltrami_coefficient R p hp q hz)
    (fun _ hz => harmonicProjD_cayleyBeltrami_coefficient R p hp r hz)]
  exact innerGamma_cayley_coefficient_eq_pairing R P p hp hΓ F hF q r

end LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport Hyperbolic

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "β" => coefficientProjection R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree hsmooth
local notation "μD" => nativeWeilPeterssonDiscSourceDirection R hp hg hgenus hΓ hfree hsmooth
local notation "Q" => nativeWeilPeterssonSourceQuadratic R hp hg hgenus hΓ hfree hsmooth
local notation "Y" => deformedNativeSurface R hgenus hΓ hp
local notation "pY" => deformedTargetCover R hgenus hΓ hp
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp

/-- Every actual local coefficient equals source gGamma at zero on its
same deformed uniformization, with the actual inverse-coordinate directions. -/
theorem nativeWeilPeterssonLocalCoefficient_eq_gGamma_zero
    (a : TeichmullerSpace.{0,0} R) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (j k : Fin (3 * g - 3)) :
    coeff a j k ((chart a) (β ν.val)) =
      TakhtajanTeo.gGamma (DiskPoincare.liftedDiscGroup (deformedGroup hΓ ν))
        (μD ν P F hF (Pi.single j 1)) (μD ν P F hF (Pi.single k 1)) 0 := by
  rw [nativeWeilPeterssonLocalCoefficient_eq_innerGamma
    R hp hg hgenus hΓ hfree hsmooth a ν P F hF j k]
  symm
  apply TakhtajanTeo.gGamma_zero_eq_innerGamma
  · intro z hz
    exact NativeHarmonicBeltrami.harmonicProjD_cayleyBeltrami_coefficient
      (Y ν) (pY ν) (hpY ν) (Q ν P F hF (Pi.single j 1)) hz
  · intro z hz
    exact NativeHarmonicBeltrami.harmonicProjD_cayleyBeltrami_coefficient
      (Y ν) (pY ν) (hpY ν) (Q ν P F hF (Pi.single k 1)) hz

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
