module

public import LowDimensionalTopology.Geometry.Teichmuller.SmoothLiftedCoefficientDescent
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCoefficientProjection

/-!
# Smoothness of the actual source marking with its original coefficient

The source marking's chosen manifold charts are used throughout its lift and
coefficient construction. The existing manifold descent reads their complete
atlas as a native surface, retaining the exact carrier and homeomorphism.
In particular the actual coefficient projection has a smooth representative
with its original lifted coefficient and its own original QC bound.

The uniformization and coefficient realization interfaces reuse Wu Xiaobin's
Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces LiZhongQC

universe u

/-- The given source marking itself is smooth when its original lifted
coefficient admits the specified smooth uniformly subunit representative. -/
theorem sourceMarking_smooth_of_lifted_coefficient
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p) :
    letI := R.toRiemannAtlas.toChartedSpace
    ∀ (m : MarkedRS X) {σ : ℂ → ℂ} {k : ℝ},
      0 ≤ k → k < 1 → ContDiffOn ℝ ∞ σ upperHalf →
      (∀ z ∈ upperHalf, ‖σ z‖ ≤ k) →
      (s27u_liftCoeff p m.marking =ᵐ[volume.restrict upperHalf] σ) →
      ∃ F : SmoothSurfaceEquiv R.toRiemannSurface m.X.toNative.toRiemannSurface,
        F.toHomeomorph = m.marking ∧
          PreservesComplexOrientation R.toRiemannAtlas m.X.toNative.toRiemannAtlas
            F.toHomeomorph := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  intro m σ k hk0 hk1 hσ hbound hcoeff
  obtain ⟨K, hK⟩ := m.qc
  obtain ⟨E, _, hpS, hE, _, _⟩ := s27u_uniformization_transport hp m.marking ⟨K, hK⟩
  have hEq : complexDilatation (liftToC E) =ᵐ[volume.restrict upperHalf] σ := by
    filter_upwards [hcoeff, ae_restrict_mem isOpen_upperHalf.measurableSet] with z hz hzU
    exact (s27u_liftCoeff_eq_dilatation hp hpS hE.1 hzU).trans hz
  obtain ⟨hEsmooth, hEinverse, hpositive⟩ :=
    upperHalf_lift_smooth_of_coefficient E
      (h23l_lift_isKQC hp hpS hK hE.1) hk0 hk1 hσ hbound hEq
  exact uniformization_smooth_descent_ofManifold hp hpS E m.marking hE.1
    hEsmooth hEinverse hpositive

namespace TeichmullerSpace

open GammaMeasurableBeltrami

/-- The exact coefficient projection retains a smooth marking, its original
lifted coefficient, and the sharp bound from its own native coefficient norm. -/
theorem exists_smooth_coefficientProjectionBall_realization
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hPresentation : Unproved.HandleGroupPresentation g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    {p : UpperHalfPlane → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (μ : Ball Γ) {σ : ℂ → ℂ} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hσ : ContDiffOn ℝ ∞ σ upperHalf) (hbound : ∀ z ∈ upperHalf, ‖σ z‖ ≤ k)
    (hrep : planeRepresentative μ.val.val =ᵐ[volume.restrict upperHalf] σ) :
    letI := R.toRiemannAtlas.toChartedSpace
    ∃ (m : MarkedRS X)
      (F : SmoothSurfaceEquiv R.toRiemannSurface m.X.toNative.toRiemannSurface),
      F.toHomeomorph = m.marking ∧
      PreservesComplexOrientation R.toRiemannAtlas m.X.toNative.toRiemannAtlas
        F.toHomeomorph ∧
      IsKQCRS m.marking ((1 + ‖μ.val.val‖) / (1 - ‖μ.val.val‖)) ∧
      (s27u_liftCoeff p m.marking =ᵐ[volume.restrict upperHalf]
        planeRepresentative μ.val.val) ∧
      toSource R (coefficientProjectionBall R hg hgenus hPresentation hΓ hfree hp μ) =
        Quot.mk _ m := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨m, hK, hm, hclass⟩ :=
    exists_coefficientProjectionBall_realization R hg hgenus hPresentation hΓ hfree hp μ
  obtain ⟨F, hF, hpositive⟩ := sourceMarking_smooth_of_lifted_coefficient R hp m
    hk0 hk1 hσ hbound (Filter.EventuallyEq.trans hm hrep)
  exact ⟨m, F, hF, hpositive, hK, hm, hclass⟩

end TeichmullerSpace

end LowDimensionalTopology.Geometry.Teichmuller
