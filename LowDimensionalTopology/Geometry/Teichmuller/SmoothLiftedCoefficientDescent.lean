module

public import LowDimensionalTopology.Geometry.Quasiconformal.SmoothCoefficientQCRegularity
public import LowDimensionalTopology.Geometry.Teichmuller.DECoverDescent
public import LowDimensionalTopology.External.LiZhongQC.Ch07.S27_TeichmullerExistence

/-!
# Smoothness of the original map from its lifted coefficient

The actual uniformization transport supplies a QC lift of the given surface
homeomorphism. Smoothness of its lifted coefficient makes that lift and its
inverse smooth, with positive Jacobian. The existing covering descent then
packages the unchanged map between its original native surface atlases.

The inverse identity below is adapted from Wu Xiaobin's
`LiZhongQC/Lemmas/DEDescent.lean`, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
The transport and lift interfaces have the same attribution; see
`THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces LiZhongQC

universe u

/-- The given upper-half-plane homeomorphism and its actual inverse are smooth
when its genuine QC coefficient has a smooth uniformly subunit representative. -/
theorem upperHalf_lift_smooth_of_coefficient
    (E : UpperHalfPlane ≃ₜ UpperHalfPlane) {K k : ℝ} {μ : ℂ → ℂ}
    (hE : IsKQC (liftToC E) upperHalf K) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : ContDiffOn ℝ ∞ μ upperHalf)
    (hbound : ∀ z ∈ upperHalf, ‖μ z‖ ≤ k)
    (hcoeff : complexDilatation (liftToC E) =ᵐ[volume.restrict upperHalf] μ) :
    ContDiffOn ℝ ∞ (liftToC E) upperHalf ∧
      ContDiffOn ℝ ∞ (liftToC E.symm) upperHalf ∧
      ∀ z ∈ upperHalf, ‖dzbar (liftToC E) z‖ < ‖dz (liftToC E) z‖ := by
  obtain ⟨hEsmooth, hInverse, hJ⟩ :=
    Quasiconformal.isKQC_smooth_of_coefficient hE hk0 hk1 hμ hbound hcoeff
  rw [h36q_liftToC_image E] at hInverse
  have hinv : ∀ w ∈ upperHalf,
      Function.invFunOn (liftToC E) upperHalf w = liftToC E.symm w := by
    intro w hw
    have hw' : 0 < w.im := hw
    have hmem : liftToC E.symm w ∈ upperHalf := by
      rw [h23l_liftToC_eq _ hw]
      exact (E.symm _).coe_im_pos
    have hval : liftToC E (liftToC E.symm w) = w := by
      rw [h23l_liftToC_eq _ hw, h23l_liftToC_coe, Homeomorph.apply_symm_apply,
        UpperHalfPlane.ofComplex_apply_of_im_pos hw']
    have hex : ∃ a ∈ upperHalf, liftToC E a = w := ⟨_, hmem, hval⟩
    exact (h23l_liftToC_injOn E) (Function.invFunOn_mem hex) hmem
      ((Function.invFunOn_eq hex).trans hval.symm)
  refine ⟨hEsmooth, hInverse.congr (fun w hw => (hinv w hw).symm), ?_⟩
  intro z hz
  have h := hJ z hz
  unfold jacobian at h
  nlinarith [norm_nonneg (dzbar (liftToC E) z), norm_nonneg (dz (liftToC E) z)]

/-- A smooth representative of the actual lifted coefficient makes the given
QC homeomorphism itself a positive smooth equivalence of its original surfaces. -/
theorem exists_smoothSurfaceEquiv_of_lifted_coefficient
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : RiemannSurface X) (S : RiemannSurface Y)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    {p : UpperHalfPlane → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (f : X ≃ₜ Y) {K k : ℝ}
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace; IsKQCRS f K)
    {μ : ℂ → ℂ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : ContDiffOn ℝ ∞ μ upperHalf)
    (hbound : ∀ z ∈ upperHalf, ‖μ z‖ ≤ k)
    (hcoeff : letI := S.toRiemannAtlas.toChartedSpace
      s27u_liftCoeff p f =ᵐ[volume.restrict upperHalf] μ) :
    ∃ F : SmoothSurfaceEquiv R S, F.toHomeomorph = f ∧
      PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.isManifold
  obtain ⟨E, _, hpS, hE, _, _⟩ :=
    s27u_uniformization_transport hp f ⟨K, hf⟩
  have hEq : complexDilatation (liftToC E) =ᵐ[volume.restrict upperHalf] μ := by
    filter_upwards [hcoeff, ae_restrict_mem isOpen_upperHalf.measurableSet] with z hz hzU
    exact (s27u_liftCoeff_eq_dilatation hp hpS hE.1 hzU).trans hz
  obtain ⟨hEsmooth, hEinverse, hpositive⟩ :=
    upperHalf_lift_smooth_of_coefficient E
      (h23l_lift_isKQC hp hpS hf hE.1) hk0 hk1 hμ hbound hEq
  exact uniformization_smooth_descent R S hp hpS E f hE.1 hEsmooth hEinverse hpositive

end LowDimensionalTopology.Geometry.Teichmuller
