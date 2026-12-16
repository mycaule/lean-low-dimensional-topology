module

public import LowDimensionalTopology.Geometry.Quasiconformal.SmoothLocalBeltramiSolution
public import LowDimensionalTopology.Geometry.Quasiconformal.BeltramiConformal
public import LowDimensionalTopology.Geometry.Teichmuller.BeltramiCompactBounds
public import LowDimensionalTopology.External.LiZhongQC.Ch06.S23_QCOnSurfaces

/-!
# Smoothness of the given QC solution for a smooth coefficient

Near each original point, the proved smooth local Beltrami construction
provides a positive smooth model with the same coefficient. The given QC
solution differs from that model by an actual conformal map. Its local
inverse is the inverse conformal map followed by the smooth model inverse.
Thus the original map and its original inverse are smooth on their actual
domains, and the original Jacobian is positive everywhere there.

The conformal-relative-map and local-solution interfaces reuse Wu Xiaobin's
Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0), together with the
proved native elliptic regularity theorem. See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Filter MeasureTheory Topology
open scoped ContDiff

namespace LowDimensionalTopology.Geometry.Quasiconformal

open LiZhongQC

/-- A smooth subunit coefficient makes the supplied QC map a positive
smooth diffeomorphism of its original open domain onto its actual image. -/
theorem isKQC_smooth_of_coefficient
    {f μ : ℂ → ℂ} {U : Set ℂ} {K k : ℝ}
    (hf : IsKQC f U K) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : ContDiffOn ℝ ∞ μ U) (hbound : ∀ z ∈ U, ‖μ z‖ ≤ k)
    (hcoeff : complexDilatation f =ᵐ[volume.restrict U] μ) :
    ContDiffOn ℝ ∞ f U ∧
      ContDiffOn ℝ ∞ (Function.invFunOn f U) (f '' U) ∧
      ∀ z ∈ U, 0 < jacobian f z := by
  have hlocal : ∀ z ∈ U,
      ContDiffAt ℝ ∞ f z ∧
        ContDiffAt ℝ ∞ (Function.invFunOn f U) (f z) ∧
        0 < jacobian f z := by
    intro z hz
    obtain ⟨V, e, hV, hzV, hVU, he, hei, hePDE, heJ⟩ :=
      exists_smooth_local_beltrami_homeomorph hf.1 hz hμ ((hbound z hz).trans_lt hk1)
    have heDz (w : ℂ) : dz (e : ℂ → ℂ) w ≠ 0 := by
      intro hw
      have hpos := heJ w
      rw [jacobian, hw, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub] at hpos
      exact (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _))) hpos
    have heCoeff : EqOn (complexDilatation (e : ℂ → ℂ)) μ V := by
      intro w hw
      rw [complexDilatation, hePDE w hw, mul_div_cancel_right₀ _ (heDz w)]
    have heHomeo : IsHomeomorphOnto (e : ℂ → ℂ) V (e '' V) := by
      refine ⟨e.continuous.continuousOn, e.injective.injOn, rfl, ?_⟩
      apply e.symm.continuous.continuousOn.congr
      rintro _ ⟨w, hw, rfl⟩
      rw [e.injective.injOn.leftInvOn_invFunOn hw, e.symm_apply_apply]
    have heQC : IsKQC (e : ℂ → ℂ) V ((1 + k) / (1 - k)) := by
      apply isKQC_of_contDiffOn_jacobian_pos_bound hV
        (he.of_le (by simp)).contDiffOn heHomeo (fun w _ => heJ w) hk0 hk1
      intro w hw
      rw [heCoeff hw]
      exact hbound w (hVU hw)
    have hfV := nx_isKQC_restrict hf hV hVU
    let H : ℂ → ℂ := f ∘ Function.invFunOn (e : ℂ → ℂ) V
    have hH : IsConformalOnto H (e '' V) (f '' V) :=
      common_beltrami_coefficient_relative_conformal heQC hfV
        (ae_restrict_of_forall_mem hV.measurableSet (fun w hw => heCoeff hw))
        (ae_restrict_of_ae_restrict_of_subset hVU hcoeff)
    have hEV : IsOpen (e '' V) := e.isOpenMap V hV
    have hfVopen : IsOpen (f '' V) := isOpen_image_of_isKQC hfV
    have hHsmooth : ContDiffOn ℝ ∞ H (e '' V) :=
      (hH.1.contDiffOn hEV).restrict_scalars ℝ
    have hHinv := hH.symm hEV
    have hHinvSmooth : ContDiffOn ℝ ∞ (Function.invFunOn H (e '' V)) (f '' V) :=
      (hHinv.1.contDiffOn hfVopen).restrict_scalars ℝ
    have hfactor : EqOn f (H ∘ e) V := by
      intro w hw
      simp only [H, Function.comp_apply, e.injective.injOn.leftInvOn_invFunOn hw]
    have hfactorAt : f =ᶠ[𝓝 z] H ∘ e := by
      filter_upwards [hV.mem_nhds hzV] with w hw
      exact hfactor hw
    have hforward : ContDiffAt ℝ ∞ f z :=
      ((hHsmooth.contDiffAt (hEV.mem_nhds (mem_image_of_mem e hzV))).comp z
        he.contDiffAt).congr_of_eventuallyEq hfactorAt
    have hinverseFactor : EqOn (Function.invFunOn f U)
        ((e.symm : ℂ → ℂ) ∘ Function.invFunOn H (e '' V)) (f '' V) := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hf.2.2.1.2.1.leftInvOn_invFunOn (hVU hw), Function.comp_apply]
      have hHw : H (e w) = f w := (hfactor hw).symm
      rw [← hHw, hH.2.1.leftInvOn_invFunOn (mem_image_of_mem e hw), e.symm_apply_apply]
    have hinverseAt : Function.invFunOn f U =ᶠ[𝓝 (f z)]
        (e.symm : ℂ → ℂ) ∘ Function.invFunOn H (e '' V) := by
      filter_upwards [hfVopen.mem_nhds (mem_image_of_mem f hzV)] with w hw
      exact hinverseFactor hw
    have hinverse : ContDiffAt ℝ ∞ (Function.invFunOn f U) (f z) :=
      (hei.contDiffAt.comp (f z)
        (hHinvSmooth.contDiffAt (hfVopen.mem_nhds (mem_image_of_mem f hzV))))
          |>.congr_of_eventuallyEq hinverseAt
    have hHd : DifferentiableAt ℂ H (e z) :=
      hH.1.differentiableAt (hEV.mem_nhds (mem_image_of_mem e hzV))
    have hHder : deriv H (e z) ≠ 0 :=
      deriv_ne_zero_of_injOn hEV hH.1 hH.2.1 (mem_image_of_mem e hzV)
    have hHJ : 0 < jacobian H (e z) := by
      rw [jacobian, dz_eq_deriv hHd, (cauchyRiemann_iff.mp hHd).2,
        norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hHder)
    have hJfactor : jacobian f z = jacobian (H ∘ e) z := by
      simp only [jacobian, dz, dzbar, hfactorAt.fderiv_eq]
    refine ⟨hforward, hinverse, ?_⟩
    rw [hJfactor, s23_c2_jacobian_comp (he.differentiable (by simp) z) (hHd.restrictScalars ℝ)]
    exact mul_pos hHJ (heJ z)
  refine ⟨fun z hz => (hlocal z hz).1.contDiffWithinAt, ?_, fun z hz => (hlocal z hz).2.2⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hlocal z hz).2.1.contDiffWithinAt

end LowDimensionalTopology.Geometry.Quasiconformal
