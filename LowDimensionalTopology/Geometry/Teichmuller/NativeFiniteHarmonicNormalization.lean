/-
The finite complexification and normalized solution use the conventions of
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0), S7Cor79.s7g_c79_sig
and Eq124General.e124_wU_eq_fMuSym. The latter's complete existing proof is
reused through HalfPlaneVariation; the native frame comparison below is
assembled from this project's actual compatible L-infinity representatives.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicComplexCoefficient
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerPrimitive
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscHarmonicRepresentatives

/-! # The actual finite native family on the real parameter diagonal

The canonical half-plane frame is pointwise harmonic in the source
convention. Its finite sum represents the same native coefficient almost
everywhere, and the actual normalized map equals the source's finite
complexified solution on the real diagonal. No spatial derivative or
parameter regularity is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate BigOperators

namespace TakhtajanTeo

/-- The independent finite complexification restricts on the real diagonal
to the actual reflection extension, including its zero value on the axis. -/
theorem finiteHarmonicComplexCoefficient_diagonal {d : ℕ}
    (a : Fin d → ℂ → ℂ) (t : Fin d → ℂ) :
    finiteHarmonicComplexCoefficient a (t, fun i => conj (t i)) =
      extU (fun z => ∑ i, t i * a i z) := by
  funext z
  by_cases hu : 0 < z.im
  · have hl : ¬ z.im < 0 := not_lt.mpr hu.le
    simp only [finiteHarmonicComplexCoefficient, extU, ite_eq_left hu,
      ite_eq_right hl, add_zero]
  · simp only [finiteHarmonicComplexCoefficient, extU, ite_eq_right hu,
      zero_add, map_sum, map_mul]

end TakhtajanTeo

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open GammaMeasurableBeltrami LiZhongQC TakhtajanTeo

/-- A finite coefficient representing the actual native class gives the
same normalized solution on the real diagonal. Its strict norm bound is
inherited from the actual ball, rather than supplied as a new premise. -/
theorem normalizedMap_eq_finiteHarmonicSolution_of_ae
    {Γ : Subgroup Deck} (ν : Ball Γ) {d : ℕ}
    (a : Fin d → ℂ → ℂ) (t : Fin d → ℂ)
    (hae : planeRepresentative ν.val.val =ᵐ[volume.restrict upperHalf]
      fun z => ∑ i, t i * a i z) :
    normalizedMap ν = normalizedSolution
      (finiteHarmonicComplexCoefficient a (t, fun i => conj (t i))) := by
  let b : ℂ → ℂ := fun z => ∑ i, t i * a i z
  have hbound := planeRepresentative_isBeltramiCoeff ν.val.val
  have hν : ‖ν.val.val‖ < 1 := Ball.norm_lt_one ν
  have hraw : IsBeltramiCoeff b upperHalf ‖ν.val.val‖ := by
    refine ⟨hbound.1.congr hae, ?_⟩
    filter_upwards [hae, hbound.2] with z hz hb
    change ‖∑ i, t i * a i z‖ ≤ ‖ν.val.val‖
    rwa [← hz]
  have hf : normalizedMap ν = fMuSym b := by
    change s27u_fSym (planeRepresentative ν.val.val) = s27u_fSym b
    exact s27u_fSym_congr_ae (norm_nonneg _) hν hbound
      (norm_nonneg _) hν hraw hae
  have hs : wU b = fMuSym b := by
    simpa only [one_mul] using e124_wU_eq_fMuSym (norm_nonneg _) hraw
      (ε := 1) (by simpa only [norm_one, one_mul] using hν)
  exact hf.trans (hs.symm.trans (congrArg normalizedSolution
    (finiteHarmonicComplexCoefficient_diagonal a t).symm))

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport LiZhongQC
open HarmonicFirstVariation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : LiZhongQC.IsFuchsian Γ)

local notation "I" => Fin (3 * g - 3)
local notation "L" => weightedLinearBersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hp
local notation "q" => nativeWeilPeterssonHarmonicFrame (Γ := Γ) R hp hg hgenus hΓ
local notation "μ" => fun j : I => NativeHarmonicBeltrami.ofQuadratic (Γ := Γ) R p hp (q j)
local notation "N" => nativeWeilPeterssonHarmonicParameter
  (Γ := Γ) (p := p) (g := g) R hp hg hgenus hΓ

/-- The original canonical harmonic frame on the upper half-plane. -/
def nativeWeilPeterssonHalfPlaneHarmonicFrame (j : I) : ℂ → ℂ :=
  harmonicPlane R p (q j)

local notation "a" => nativeWeilPeterssonHalfPlaneHarmonicFrame R hp hg hgenus hΓ

/-- The same canonical frame has the source's actual harmonic witnesses. -/
theorem nativeWeilPeterssonHalfPlaneHarmonicFrame_isHarmonicU (j : I) :
    TakhtajanTeo.IsHarmonicU (a j)
      (fun z => (-1 / 2 : ℂ) * QuadraticBergman.uniformizedQuadratic R p (q j) z) :=
  harmonicPlane_isHarmonicU R p hp (q j)

/-- The compatible frame's chosen planar representative is this canonical
function almost everywhere on the upper half-plane. -/
theorem nativeWeilPeterssonHalfPlaneHarmonicFrame_coe_ae (j : I) :
    planeRepresentative (μ j).val =ᵐ[volume.restrict upperHalf] a j :=
  NativeHarmonicBeltrami.planeRepresentative_ofQuadratic_ae R p hp (q j)

/-- The original finite harmonic parameter has the pointwise finite sum of
the same canonical half-plane frame as its a.e. representative. -/
theorem nativeWeilPeterssonHarmonicParameter_halfPlaneFrame_ae
    (t : I → ℂ) (ht : ‖(L).symm t‖ < 1 / 2) :
    planeRepresentative (N t ht).val.val =ᵐ[volume.restrict upperHalf]
      fun z => ∑ j : I, t j * a j z := by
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
  apply ae_plane_iff.mpr
  filter_upwards [hν] with z hz
  simpa only [planeRepresentative_coe, nativeWeilPeterssonHalfPlaneHarmonicFrame,
    harmonicPlane_eq_coefficient] using hz

/-- The actual native finite family is the same source complexified solution
on its real parameter diagonal, throughout the original coordinate domain. -/
theorem nativeWeilPeterssonHarmonicParameter_normalizedMap
    (t : I → ℂ) (ht : ‖(L).symm t‖ < 1 / 2) :
    normalizedMap (N t ht) = LiZhongQC.normalizedSolution
      (TakhtajanTeo.finiteHarmonicComplexCoefficient a (t, fun j => conj (t j))) :=
  normalizedMap_eq_finiteHarmonicSolution_of_ae (N t ht) a t
    (nativeWeilPeterssonHarmonicParameter_halfPlaneFrame_ae R hp hg hgenus hΓ t ht)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
