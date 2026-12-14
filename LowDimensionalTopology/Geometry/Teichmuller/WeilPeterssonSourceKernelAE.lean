module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSourceKernels

/-!
# Almost-everywhere invariance of the original source kernels

The genuine inner principal values and ordinary outer integrals depend only
on the Euclidean almost-everywhere classes of the original coefficients.
The resulting kernel identities hold at every pair of evaluation points.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

open LiZhongQC GammaMeasurableBeltrami

private theorem source_upperExtension_eq_of_aeEq {μ ν : ℍ → ℂ}
    (h : μ =ᵐ[flatArea] ν) : upperExtension μ =ᵐ[volume] upperExtension ν := by
  apply ae_of_ae_restrict_of_ae_restrict_compl upperHalf
  · rw [← map_flat_coe, UpperHalfPlane.measurableEmbedding_coe.ae_map_iff]
    filter_upwards [h] with η hη
    simp only [upperExtension, hη]
  · apply ae_restrict_of_forall_mem isOpen_upperHalf.measurableSet.compl
    intro η hη
    simp only [upperExtension, show ¬0 < η.im from hη, dite_false]

private theorem source_innerInput_eq_of_aeEq {μ ν : ℍ → ℂ}
    (h : μ =ᵐ[flatArea] ν) (z : ℍ) :
    innerInput μ z =ᵐ[volume] innerInput ν z := by
  apply source_upperExtension_eq_of_aeEq
  filter_upwards [h] with η hη
  simp only [hη]

/-- Almost-everywhere equality of both original coefficients preserves the
actual ordered principal-value kernel at every pair of upper points. -/
theorem bilinear_eq_of_aeEq {μ μ' ν ν' : ℍ → ℂ}
    (hμ : μ =ᵐ[flatArea] μ') (hν : ν =ᵐ[flatArea] ν') (ζ z : ℍ) :
    bilinear μ ν ζ z = bilinear μ' ν' ζ z := by
  have hinner := hilbertHSmooth_congr_ae (source_innerInput_eq_of_aeEq hν z)
  have houter : outerInput μ ν z =ᵐ[volume] outerInput μ' ν' z := by
    apply source_upperExtension_eq_of_aeEq
    filter_upwards [hμ] with η hη
    rw [hη, hinner]
  unfold bilinear
  rw [hilbertHSmooth_congr_ae houter]

/-- Almost-everywhere equality preserves the original ordinary mixed kernel
without requiring a pointwise identity of the chosen representatives. -/
theorem sesquilinear_eq_of_aeEq {μ μ' ν ν' : ℍ → ℂ}
    (hμ : μ =ᵐ[flatArea] μ') (hν : ν =ᵐ[flatArea] ν') (ζ z : ℍ) :
    sesquilinear μ ν ζ z = sesquilinear μ' ν' ζ z := by
  unfold sesquilinear
  apply integral_congr_ae
  filter_upwards [hν] with ξ hξ
  apply integral_congr_ae
  filter_upwards [hμ] with η hη
  simp only [sesquilinearIntegrand, hη, hξ]

/-- The full source four-direction kernel depends only on the four actual
almost-everywhere coefficient classes. -/
theorem four_eq_of_aeEq {u u' v v' w w' s s' : ℍ → ℂ}
    (hu : u =ᵐ[flatArea] u') (hv : v =ᵐ[flatArea] v')
    (hw : w =ᵐ[flatArea] w') (hs : s =ᵐ[flatArea] s') (ζ z : ℍ) :
    four u v w s ζ z = four u' v' w' s' ζ z := by
  simp only [four, bilinear_eq_of_aeEq hu hw, bilinear_eq_of_aeEq hw hu,
    bilinear_eq_of_aeEq hv hs, bilinear_eq_of_aeEq hs hv,
    sesquilinear_eq_of_aeEq hu hv, sesquilinear_eq_of_aeEq hs hw]

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel
