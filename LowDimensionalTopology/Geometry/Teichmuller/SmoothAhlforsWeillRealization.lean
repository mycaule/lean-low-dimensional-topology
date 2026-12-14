module

public import LowDimensionalTopology.Geometry.Teichmuller.SmoothSourceCoefficientDescent
public import LowDimensionalTopology.Geometry.Teichmuller.NativeInverseBersGermContinuity

/-!
# The actual smooth Ahlfors-Weill marking

The existing section coefficient is smooth on the original upper half-plane:
its formula is a polynomial weight times the original lower holomorphic
function evaluated at the conjugate point. Its actual native coefficient
class therefore has a smooth QC realization with precisely the original
projection value and norm bound.

The literal coefficient and section reuse Wu Xiaobin's
Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Complex
open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces LiZhongQC GammaMeasurableBeltrami NormalizedCoefficientTransport

namespace BersWeighted

variable {Γ : Subgroup Deck}

/-- The existing literal planar section coefficient is smooth everywhere in
the original open half-plane. -/
theorem ahlforsWeill_planar_contDiffOn (φ : Automorphic Γ) :
    ContDiffOn ℝ ∞ (l333_mu (φ.toSource : ℂ → ℂ)) upperHalf := by
  have hφ : ContDiffOn ℝ ∞ (φ.toSource : ℂ → ℂ) lowerHalf :=
    (φ.toSource.property.1.contDiffOn isOpen_lowerHalf).restrict_scalars ℝ
  have hc : ContDiffOn ℝ ∞ (fun z : ℂ => (φ.toSource : ℂ → ℂ) (conj z))
      upperHalf :=
    hφ.comp Complex.conjCLE.contDiff.contDiffOn (fun _ hz => l333_bel_conj_mem hz)
  have hy : ContDiff ℝ ∞ (fun z : ℂ => (z.im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
  have hs : ContDiffOn ℝ ∞
      (fun z : ℂ => -2 * (z.im : ℂ) ^ 2 * (φ.toSource : ℂ → ℂ) (conj z))
      upperHalf :=
    (contDiff_const.mul (hy.pow 2)).contDiffOn.mul hc
  apply hs.congr
  intro z hz
  exact indicator_of_mem hz _

/-- The original native section class is represented by the same smooth
planar coefficient used in the source section theorem. -/
theorem ahlforsWeill_planar_ae (φ : Automorphic Γ) :
    planeRepresentative (ahlforsWeill φ).val =ᵐ[volume.restrict upperHalf]
      l333_mu (φ.toSource : ℂ → ℂ) := by
  apply ae_plane_iff.mpr
  filter_upwards [ahlforsWeill_coe_ae φ] with z hz
  exact (planeRepresentative_coe _ z).trans
    (hz.trans (ahlforsWeillCoefficient_eq_source φ z).symm)

end BersWeighted

namespace TeichmullerSpace

universe u

/-- The actual half-unit section admits a smooth original marking with its
literal coefficient class, original projection value, and exact QC bound. -/
theorem exists_smooth_ahlforsWeill_realization
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hPresentation : Unproved.HandleGroupPresentation g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    {p : UpperHalfPlane → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (φ : BersWeighted.Automorphic Γ) (hφ : ‖φ‖ < 1 / 2) :
    letI := R.toRiemannAtlas.toChartedSpace
    ∃ (m : MarkedRS X)
      (F : SmoothSurfaceEquiv R.toRiemannSurface m.X.toNative.toRiemannSurface),
      F.toHomeomorph = m.marking ∧
      PreservesComplexOrientation R.toRiemannAtlas m.X.toNative.toRiemannAtlas
        F.toHomeomorph ∧
      IsKQCRS m.marking
        ((1 + ‖(BersWeighted.ahlforsWeill φ).val‖) /
          (1 - ‖(BersWeighted.ahlforsWeill φ).val‖)) ∧
      (s27u_liftCoeff p m.marking =ᵐ[volume.restrict upperHalf]
        planeRepresentative (BersWeighted.ahlforsWeill φ).val) ∧
      toSource R (coefficientProjectionBall R hg hgenus hPresentation hΓ hfree hp
        (ahlforsWeillBall φ hφ)) = Quot.mk _ m := by
  apply exists_smooth_coefficientProjectionBall_realization R hg hgenus hPresentation
    hΓ hfree hp (ahlforsWeillBall φ hφ)
    (k := 2 * ‖φ‖) (mul_nonneg (by norm_num) (norm_nonneg φ)) (by linarith)
    (BersWeighted.ahlforsWeill_planar_contDiffOn φ) _
    (BersWeighted.ahlforsWeill_planar_ae φ)
  intro z hz
  rw [BersWeighted.ahlforsWeillCoefficient_eq_source φ ⟨z, hz⟩]
  exact BersWeighted.norm_ahlforsWeillCoefficient_le φ ⟨z, hz⟩

end TeichmullerSpace

end LowDimensionalTopology.Geometry.Teichmuller
