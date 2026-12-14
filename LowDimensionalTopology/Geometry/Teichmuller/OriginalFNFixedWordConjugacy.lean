/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealBranchWordSeparation
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Conjugacy.ConjugacyClasses

/-! Real common-foot separation determines the actual positive conjugator,
not merely its projected map on the cuff circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC Fuchsian

/-- The positive logarithmic clock of an actual raw diagonal frame. -/
theorem raw_positive_frame_projective_clock
    (S E : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (W : Matrix (Fin 2) (Fin 2) ℝ) (q p m : ℝ)
    (hq : q ≠ 0) (hW : W = q • S.val) (hm : 0 < m) (hgap : m < p)
    (hd : E⁻¹.val * W * E.val = !![p, 0; 0, m]) :
    realSLMobius (E⁻¹ * S * E) =
      realSLMobius (hLogDilationSL (Real.log (p / m) / 2)) := by
  apply realSLMobius_ext_action
  intro z
  rw [raw_parameter_frame_dilation_action W S E q p m hq hW (hm.trans hgap) hm hd]
  apply UpperHalfPlane.ext
  rw [verticalDilationSL_coe, hLogDilationSL_coe]
  congr 2
  rw [show 2 * (Real.log (p / m) / 2) = Real.log (p / m) by ring,
    Real.exp_log (div_pos (hm.trans hgap) hm)]

/-- Actual conjugacy of two positive dilation clocks preserves their full
positive real parameter. -/
theorem positive_dilation_conjugator_parameter_eq
    (P : Matrix.SpecialLinearGroup (Fin 2) ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hP : realSLMobius (P * hLogDilationSL a * P⁻¹) = realSLMobius (hLogDilationSL b)) : a = b := by
  obtain ⟨k, hk, hscale⟩ := positive_dilation_conjugator_scale P a b ha hb hP
  have he : P * hLogDilationSL a * P⁻¹ = hLogDilationSL b :=
    realSL_positive_trace_eq_of_projection_eq _ _ (by
      rw [hSL_trace_conjugation]
      simpa [hLogDilationSL, Matrix.trace_fin_two] using
        add_pos (Real.exp_pos a) (Real.exp_pos (-a))) (by
      simpa [hLogDilationSL, Matrix.trace_fin_two] using
        add_pos (Real.exp_pos b) (Real.exp_pos (-b))) hP
  have hm : P * hLogDilationSL a = hLogDilationSL b * P := by
    calc
      _ = (P * hLogDilationSL a * P⁻¹) * P := by group
      _ = _ := congrArg (fun C => C * P) he
  have him (z : ℍ) : (P • z).im = k * z.im := by
    have h := congrArg Complex.im (hscale z)
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.coe_im] using h
  have hd (c : ℝ) (z : ℍ) : (hLogDilationSL c • z).im = Real.exp (2 * c) * z.im := by
    rw [← UpperHalfPlane.coe_im, hLogDilationSL_coe]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.coe_im]
  have hact : P • (hLogDilationSL a • UpperHalfPlane.I) =
      hLogDilationSL b • (P • UpperHalfPlane.I) := by rw [← mul_smul, hm, mul_smul]
  have hi := congrArg UpperHalfPlane.im hact
  rw [him, hd, hd, him] at hi
  change k * (Real.exp (2 * a) * 1) = Real.exp (2 * b) * (k * 1) at hi
  simp only [mul_one] at hi
  have hexp : Real.exp (2 * a) = Real.exp (2 * b) := by nlinarith only [hi, hk]
  have h := Real.exp_injective hexp
  linarith only [h]

/-- Two positive normalized comparisons agreeing on their respective
ordered feet are the SAME projective transformation when the real foot
separations agree. Equality modulo a cuff period would not suffice. -/
theorem positive_dilation_conjugators_eq_of_real_foot_separation
    (P₀ P₁ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hP₀ : realSLMobius (P₀ * hLogDilationSL a * P₀⁻¹) = realSLMobius (hLogDilationSL b))
    (hP₁ : realSLMobius (P₁ * hLogDilationSL a * P₁⁻¹) = realSLMobius (hLogDilationSL b))
    (u₀ u₁ v₀ v₁ : ℍ) (h₀ : P₀ • u₀ = v₀) (h₁ : P₁ • u₁ = v₁)
    (hreal : Real.log v₁.im - Real.log v₀.im = Real.log u₁.im - Real.log u₀.im) :
    realSLMobius P₀ = realSLMobius P₁ := by
  obtain ⟨k₀, hk₀, hscale₀⟩ := positive_dilation_conjugator_scale P₀ a b ha hb hP₀
  obtain ⟨k₁, hk₁, hscale₁⟩ := positive_dilation_conjugator_scale P₁ a b ha hb hP₁
  have hi₀ : v₀.im = k₀ * u₀.im := by
    have h := congrArg Complex.im (hscale₀ u₀)
    simpa only [h₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.coe_im] using h
  have hi₁ : v₁.im = k₁ * u₁.im := by
    have h := congrArg Complex.im (hscale₁ u₁)
    simpa only [h₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.coe_im] using h
  rw [hi₀, hi₁, Real.log_mul hk₀.ne' u₀.im_pos.ne',
    Real.log_mul hk₁.ne' u₁.im_pos.ne'] at hreal
  have hl : Real.log k₀ = Real.log k₁ := by linarith only [hreal]
  have hk : k₀ = k₁ := (Real.strictMonoOn_log.injOn hk₀ hk₁) hl
  apply realSLMobius_ext_action
  intro z
  apply UpperHalfPlane.ext
  rw [hscale₀, hscale₁, hk]

/-- Transport one true positive frame through the GIVEN projective
conjugator; its full positive diagonal parameters remain the same. -/
theorem raw_positive_frame_conjugate
    (S T E C : Matrix.SpecialLinearGroup (Fin 2) ℝ) (q p m : ℝ)
    (hq : q ≠ 0)
    (hdiag : E⁻¹.val * (q • S.val) * E.val = !![p, 0; 0, m])
    (hC : realSLMobius (C * S * C⁻¹) = realSLMobius T) :
    ∃ r : ℝ, r ≠ 0 ∧
      (C * E)⁻¹.val * (r • T.val) * (C * E).val = !![p, 0; 0, m] := by
  have hcalc :
      (C * E)⁻¹.val * (q • (C * S * C⁻¹).val) * (C * E).val =
        E⁻¹.val * (q • S.val) * E.val := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    have he : (C * E)⁻¹ * (C * S * C⁻¹) * (C * E) = E⁻¹ * S * E := by group
    exact congrArg Subtype.val he
  rcases (realSLMobius_eq_iff_sign _ _).mp hC with h | h
  · refine ⟨q, hq, ?_⟩
    rw [h]
    exact hcalc.trans hdiag
  · refine ⟨-q, neg_ne_zero.mpr hq, ?_⟩
    have hs : q • (C * S * C⁻¹).val = (-q) • T.val := by
      simp only [h, Matrix.SpecialLinearGroup.coe_neg, smul_neg, neg_smul, neg_neg]
    rw [← hs]
    exact hcalc.trans hdiag

/-- A same-word conjugacy is conjugacy of the two actual positive clocks
in their given raw frames. -/
theorem raw_positive_frames_conjugacy_clock
    (S T E F C : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (q r p m u v : ℝ) (hq : q ≠ 0) (hr : r ≠ 0)
    (hm : 0 < m) (hgap : m < p) (hv : 0 < v) (hu : v < u)
    (hE : E⁻¹.val * (q • S.val) * E.val = !![p, 0; 0, m])
    (hF : F⁻¹.val * (r • T.val) * F.val = !![u, 0; 0, v])
    (hC : realSLMobius (C * S * C⁻¹) = realSLMobius T) :
    realSLMobius ((F⁻¹ * C * E) * hLogDilationSL (Real.log (p / m) / 2) *
        (F⁻¹ * C * E)⁻¹) =
      realSLMobius (hLogDilationSL (Real.log (u / v) / 2)) := by
  have hcE := raw_positive_frame_projective_clock S E (q • S.val) q p m hq rfl hm hgap hE
  have hcF := raw_positive_frame_projective_clock T F (r • T.val) r u v hr rfl hv hu hF
  calc
    _ = realSLMobius ((F⁻¹ * C * E) * (E⁻¹ * S * E) * (F⁻¹ * C * E)⁻¹) := by
      simpa only [map_mul, map_inv] using
        congrArg (fun A => realSLMobius (F⁻¹ * C * E) * A *
          (realSLMobius (F⁻¹ * C * E))⁻¹) hcE.symm
    _ = realSLMobius (F⁻¹ * (C * S * C⁻¹) * F) := by congr 1; group
    _ = realSLMobius (F⁻¹ * T * F) := by
      simpa only [map_mul, map_inv] using
        congrArg (fun A => realSLMobius F⁻¹ * A * realSLMobius F) hC
    _ = _ := hcF

end LowDimensionalTopology.Geometry.Teichmuller
