module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicDiscNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicDiscInvariance
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonHarmonicLocalCoefficients

/-! # Canonical harmonic representatives of the original finite disc family

The chosen compatible L-infinity directions have the original canonical
harmonic coefficients almost everywhere after the actual Cayley transport.
The same native harmonic parameter has the pointwise finite sum of those
canonical coefficients almost everywhere. Pointwise harmonicity is proved
for the canonical frame, without assigning it to an arbitrary representative.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Metric
open scoped UpperHalfPlane ComplexConjugate BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

open Surfaces LiZhongQC Hyperbolic WeilPetersson

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup GammaMeasurableBeltrami.Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

/-- The actual chosen compatible representative and the canonical harmonic
coefficient have the same Cayley transport almost everywhere on the disc. -/
theorem cayleyBeltrami_ofQuadratic_ae
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    cayleyBeltrami (ofQuadratic R p hp q).val =ᵐ[volume.restrict unitDisc]
      cayleyBeltrami (coefficient R p q) := by
  have hplane : SourceKernel.upperExtension (ofQuadratic R p hp q).val =ᵐ[
      volume.restrict upperHalf] SourceKernel.upperExtension (coefficient R p q) := by
    apply GammaMeasurableBeltrami.ae_plane_iff.mpr
    filter_upwards [ofQuadratic_coe_ae R p hp q] with z hz
    dsimp only [SourceKernel.upperExtension]
    split_ifs with hzU
    · exact hz
    · exact (hzU z.coe_im_pos).elim
  have hI : IsKQC cayleyInv unitDisc 1 :=
    isKQC_one_of_conformal isOpen_ball s35a_x_isConformalOnto_cayleyInv
  filter_upwards [s23_c2_ae_pullback hI
    s35a_x_isConformalOnto_cayleyInv.2.2.subset hplane] with w hw
  have hInv : cayleyInv w = inverseCayleyFormula w := by
    simp only [cayleyInv, inverseCayleyFormula, div_eq_mul_inv, mul_assoc]
  rw [hInv] at hw
  exact congrArg (fun c : ℂ => c *
    (conj (WeightedQuadraticBergman.inverseCayleyDerivative w) /
      WeightedQuadraticBergman.inverseCayleyDerivative w)) hw

end LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

private theorem cayleyBeltrami_finite_sum {ι : Type*} [Fintype ι]
    (t : ι → ℂ) (f : ι → ℍ → ℂ) :
    cayleyBeltrami (fun z => ∑ j, t j * f j z) =
      fun w => ∑ j, t j * cayleyBeltrami (f j) w := by
  classical
  funext w
  by_cases h : 0 < (Hyperbolic.inverseCayleyFormula w).im
  · simp only [cayleyBeltrami, SourceKernel.upperExtension, dite_eq_left h,
      Finset.sum_mul, mul_assoc]
  · simp only [cayleyBeltrami, SourceKernel.upperExtension, dite_eq_right h,
      zero_mul, mul_zero, Finset.sum_const_zero]

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : LiZhongQC.IsFuchsian Γ)

local notation "I" => Fin (3 * g - 3)
local notation "L" => weightedLinearBersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hp
local notation "q" => nativeWeilPeterssonHarmonicFrame (Γ := Γ) R hp hg hgenus hΓ
local notation "μ" => fun j : I => NativeHarmonicBeltrami.ofQuadratic (Γ := Γ) R p hp (q j)
local notation "N" => nativeWeilPeterssonHarmonicParameter
  (Γ := Γ) (p := p) (g := g) R hp hg hgenus hΓ

/-- The canonical disc coefficient of the same original quadratic frame. -/
def nativeWeilPeterssonDiscHarmonicFrame (j : I) : ℂ → ℂ :=
  cayleyBeltrami (NativeHarmonicBeltrami.coefficient R p (q j))

local notation "μD" => nativeWeilPeterssonDiscHarmonicFrame R hp hg hgenus hΓ

/-- These canonical coefficients satisfy the source's pointwise bounded
harmonic predicate with their actual holomorphic witnesses. -/
theorem nativeWeilPeterssonDiscHarmonicFrame_isHarmonicD (j : I) :
    TakhtajanTeo.IsHarmonicD (μD j) :=
  NativeHarmonicBeltrami.isHarmonicD_cayleyBeltrami_coefficient R p hp (q j)

/-- The same canonical frame is invariant under the original full lifted
matrix group, retaining both signs. -/
theorem nativeWeilPeterssonDiscHarmonicFrame_isGammaInvD (j : I) :
    TakhtajanTeo.IsGammaInvD (DiskPoincare.liftedDiscGroup Γ) (μD j) :=
  NativeHarmonicBeltrami.isGammaInvD_cayleyBeltrami_coefficient R p hp (q j)

/-- The frame directions in the actual native pairing agree almost
everywhere with these canonical pointwise harmonic source coefficients. -/
theorem nativeWeilPeterssonDiscHarmonicFrame_coe_ae (j : I) :
    cayleyBeltrami (μ j).val =ᵐ[volume.restrict LiZhongQC.unitDisc] μD j :=
  NativeHarmonicBeltrami.cayleyBeltrami_ofQuadratic_ae R p hp (q j)

/-- The actual native finite parameter has precisely the pointwise finite
sum of the original canonical harmonic disc frame as an a.e. representative. -/
theorem nativeWeilPeterssonHarmonicParameter_discFrame_ae
    (t : I → ℂ) (ht : ‖(L).symm t‖ < 1 / 2) :
    nativeCayleyCoefficient (N t ht) =ᵐ[volume.restrict LiZhongQC.unitDisc]
      fun w => ∑ j : I, t j * μD j w := by
  classical
  have hsum : (N t ht).val.val = ∑ j : I, t j • (μ j).val := by
    simpa only [map_sum, map_smul, Submodule.subtypeL_apply,
      nativeWeilPeterssonHarmonicParameter, ahlforsWeillBall] using
      congrArg (compatibleClosedSubmodule Γ).subtypeL
        (nativeWeilPeterssonHarmonicFrame_sum R hp hg hgenus hΓ t).symm
  have hscalar (j : I) :
      (fun z : ℍ => (t j • (μ j).val) z) =ᵐ[volume]
        fun z => t j * NativeHarmonicBeltrami.coefficient R p (q j) z := by
    filter_upwards [Lp.coeFn_smul (𝕜 := ℂ) (t j) (μ j).val,
      NativeHarmonicBeltrami.ofQuadratic_coe_ae R p hp (q j)] with z hs hq
    simpa only [Pi.smul_apply, smul_eq_mul, hq] using hs
  have hν : ((N t ht).val.val : ℍ → ℂ) =ᵐ[volume]
      fun z => ∑ j : I, t j * NativeHarmonicBeltrami.coefficient R p (q j) z := by
    have ha := (Lp.coeFn_finsetSum Finset.univ
      (fun j : I => t j • (μ j).val)).trans (eventuallyEq_sum (fun j _ => hscalar j))
    filter_upwards [ha] with z hz
    simpa only [← hsum, Finset.sum_apply] using hz
  have hC := nativeCayleyCoefficient_eq_cayleyBeltrami_of_ae (N t ht)
    (fun z => ∑ j : I, t j * NativeHarmonicBeltrami.coefficient R p (q j) z)
    (ae_hyperbolic_iff.mp hν)
  exact hC.trans (Eventually.of_forall fun w => congrFun
    (cayleyBeltrami_finite_sum t (fun j => NativeHarmonicBeltrami.coefficient R p (q j))) w)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
