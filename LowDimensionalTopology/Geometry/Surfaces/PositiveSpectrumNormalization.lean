/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectra

/-! A fixed positive coordinate gives a continuous global section of the
actual positive-spectrum quotient. The quotient topology is exactly the
topology of these normalized spectra, without a finite-coordinate replacement.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- Normalize the entire actual positive spectrum at one fixed source class. -/
def normalizePositiveSpectrum (a₀ : EssentialSimpleFreeClass X) (f : PositiveSpectrum X) :
    PositiveSpectrum X :=
  fun a => ⟨(f a : ℝ) / (f a₀ : ℝ), div_pos (f a).property (f a₀).property⟩

@[simp] theorem normalizePositiveSpectrum_apply (a₀ a : EssentialSimpleFreeClass X)
    (f : PositiveSpectrum X) :
    (normalizePositiveSpectrum a₀ f a : ℝ) = (f a : ℝ) / (f a₀ : ℝ) := rfl

@[simp] theorem normalizePositiveSpectrum_base (a₀ : EssentialSimpleFreeClass X)
    (f : PositiveSpectrum X) : (normalizePositiveSpectrum a₀ f a₀ : ℝ) = 1 :=
  div_self (ne_of_gt (f a₀).property)

theorem continuous_normalizePositiveSpectrum (a₀ : EssentialSimpleFreeClass X) :
    Continuous (normalizePositiveSpectrum a₀ : PositiveSpectrum X → PositiveSpectrum X) := by
  apply continuous_pi
  intro a
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp (continuous_apply a)).div
    (continuous_subtype_val.comp (continuous_apply a₀)) (fun f => ne_of_gt (f a₀).property)

/-- Normalization retains exactly the original common-positive-scale ray. -/
theorem projectivize_normalizePositiveSpectrum (a₀ : EssentialSimpleFreeClass X)
    (f : PositiveSpectrum X) :
    projectivizePositiveSpectrum (normalizePositiveSpectrum a₀ f) = projectivizePositiveSpectrum f := by
  apply (projectivizePositiveSpectrum_eq_iff _ _).mpr
  refine ⟨(f a₀ : ℝ)⁻¹, inv_pos.mpr (f a₀).property, fun a => ?_⟩
  exact div_eq_inv_mul _ _

theorem normalizePositiveSpectrum_eq_of_scale (a₀ : EssentialSimpleFreeClass X)
    {f g : PositiveSpectrum X} (h : positiveSpectrumScaleSetoid X f g) :
    normalizePositiveSpectrum a₀ f = normalizePositiveSpectrum a₀ g := by
  obtain ⟨c, hc, hfg⟩ := h
  funext a
  apply Subtype.ext
  change (f a : ℝ) / (f a₀ : ℝ) = (g a : ℝ) / (g a₀ : ℝ)
  change ∀ a, (f a : ℝ) = c * (g a : ℝ) at hfg
  rw [hfg a, hfg a₀, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- The unique normalized representative of an actual positive spectrum ray. -/
def projectivePositiveSpectrumNormalize (a₀ : EssentialSimpleFreeClass X) :
    ProjectivePositiveSpectrum X → PositiveSpectrum X :=
  Quotient.lift (normalizePositiveSpectrum a₀) (fun _ _ h => normalizePositiveSpectrum_eq_of_scale a₀ h)

@[simp] theorem projectivePositiveSpectrumNormalize_mk (a₀ : EssentialSimpleFreeClass X)
    (f : PositiveSpectrum X) :
    projectivePositiveSpectrumNormalize a₀ (projectivizePositiveSpectrum f) =
      normalizePositiveSpectrum a₀ f := rfl

theorem continuous_projectivePositiveSpectrumNormalize (a₀ : EssentialSimpleFreeClass X) :
    Continuous (projectivePositiveSpectrumNormalize a₀) := by
  apply isQuotientMap_projectivizePositiveSpectrum.continuous_iff.mpr
  exact continuous_normalizePositiveSpectrum a₀

@[simp] theorem projectivize_projectivePositiveSpectrumNormalize
    (a₀ : EssentialSimpleFreeClass X) (p : ProjectivePositiveSpectrum X) :
    projectivizePositiveSpectrum (projectivePositiveSpectrumNormalize a₀ p) = p := by
  induction p using Quotient.inductionOn with
  | h f => exact projectivize_normalizePositiveSpectrum a₀ f

/-- The normalized section embeds the original quotient in the full
positive product with its actual product topology. -/
theorem isEmbedding_projectivePositiveSpectrumNormalize (a₀ : EssentialSimpleFreeClass X) :
    IsEmbedding (projectivePositiveSpectrumNormalize a₀) := by
  apply IsEmbedding.of_comp (continuous_projectivePositiveSpectrumNormalize a₀)
    isQuotientMap_projectivizePositiveSpectrum.continuous
  have heq : projectivizePositiveSpectrum ∘ projectivePositiveSpectrumNormalize a₀ = id :=
    funext (projectivize_projectivePositiveSpectrumNormalize a₀)
  rw [heq]
  exact IsEmbedding.id

/-- The actual projective spectrum embeds precisely when its entire
normalized spectrum does. This uses the existing quotient topology. -/
theorem isEmbedding_projectivizePositiveSpectrum_iff_normalize
    {Y : Type v} [TopologicalSpace Y] (a₀ : EssentialSimpleFreeClass X)
    (f : Y → PositiveSpectrum X) (hf : Continuous f) :
    IsEmbedding (projectivizePositiveSpectrum ∘ f) ↔ IsEmbedding (normalizePositiveSpectrum a₀ ∘ f) := by
  constructor
  · intro h
    exact (isEmbedding_projectivePositiveSpectrumNormalize a₀).comp h
  · intro h
    exact IsEmbedding.of_comp
      (isQuotientMap_projectivizePositiveSpectrum.continuous.comp hf)
      (continuous_projectivePositiveSpectrumNormalize a₀) h

end LowDimensionalTopology.Geometry.Surfaces
