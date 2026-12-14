/-
Adapted from QCV.qcv_lintegral_image_eq in TakhtajanTeo/Ch1/QCVariationPlane.lean
(owner credited there as 下属5), xiaodaonaoyangyang-prog/takhtajan_teo_wp,
commit 8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
The same full-measure differentiability locus and QC preservation of null
images are used for the actual complex Bochner integral on a measurable subset.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.QCVariationPlane
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter

namespace TakhtajanTeo.QCV
open LiZhongQC

/-- Quasiconformal change of variables for the complex set integral on any
measurable subset of the QC domain. Pointwise differentiability and
integrability are not additional premises. -/
theorem qcv_integral_image_subset_eq {f : ℂ → ℂ} {D S : Set ℂ} {K : ℝ}
    (hf : IsKQC f D K) (hS : MeasurableSet S) (hSD : S ⊆ D) (G : ℂ → ℂ) :
    (∫ w in f '' S, G w) = ∫ z in S, (jacobian f z : ℂ) * G (f z) := by
  let A := S ∩ {z | DifferentiableAt ℝ f z}
  have hA : MeasurableSet A := hS.inter (measurableSet_of_differentiableAt ℝ f)
  have hAS : A ⊆ S := inter_subset_left
  have hAD : A ⊆ D := hAS.trans hSD
  have hnull : volume (S \ A) = 0 := by
    have h := ae_restrict_of_ae_restrict_of_subset hSD (thm9_3_differentiable_ae hf)
    rw [ae_restrict_iff' hS, ae_iff] at h
    exact measure_mono_null (fun z hz => fun h' => hz.2 ⟨hz.1, h' hz.1⟩) h
  have himg_null : volume (f '' (S \ A)) = 0 :=
    ac_n_volume_image_null_of_isKQC hf (fun z hz => hSD hz.1) hnull
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume hA
    (fun z hz => hz.2.hasFDerivAt.hasFDerivWithinAt) (hf.2.2.1.2.1.mono hAD) G
  have hset1 : (f '' S : Set ℂ) =ᵐ[volume] (f '' A : Set ℂ) := by
    refine ae_eq_set.2 ⟨measure_mono_null ?_ himg_null, ?_⟩
    · rintro _ ⟨⟨z, hz, rfl⟩, hzA⟩
      exact ⟨z, ⟨hz, fun h => hzA ⟨z, h, rfl⟩⟩, rfl⟩
    · rw [sdiff_eq_empty.2 (image_mono hAS), measure_empty]
  have hset2 : (A : Set ℂ) =ᵐ[volume] (S : Set ℂ) :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hAS, measure_empty], hnull⟩
  calc
    _ = ∫ w in f '' A, G w := setIntegral_congr_set hset1
    _ = ∫ z in A, |(fderiv ℝ f z).det| • G (f z) := hcv
    _ = ∫ z in A, (jacobian f z : ℂ) * G (f z) := by
      apply setIntegral_congr_fun hA
      intro z hz
      dsimp only
      have he : (fderiv ℝ f z).det = jacobian f z := det_fderiv_eq_jacobian hz.2
      rw [he,
        abs_of_nonneg (ac_j_jacobian_nonneg hf (hAD hz) hz.2), Complex.real_smul]
    _ = _ := setIntegral_congr_set hset2

end TakhtajanTeo.QCV
