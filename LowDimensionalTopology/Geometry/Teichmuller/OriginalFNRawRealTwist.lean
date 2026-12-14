/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRawFootPhaseFormula
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPositiveNormalizerSide

/-! The actual real separation of two fixed neighboring cuff words is
independent of the positive frame. This preserves the full real separation,
rather than only its image under `Circle.exp`. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian

/-- A conjugator of positive dilation clocks is one positive real scaling
on the WHOLE half-plane. -/
theorem positive_dilation_conjugator_scale
    (P : Matrix.SpecialLinearGroup (Fin 2) ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hP : realSLMobius (P * hLogDilationSL a * P⁻¹) = realSLMobius (hLogDilationSL b)) :
    ∃ k : ℝ, 0 < k ∧ ∀ z : ℍ, ((P • z : ℍ) : ℂ) = (k : ℂ) * z := by
  have he : P * hLogDilationSL a * P⁻¹ = hLogDilationSL b :=
    realSL_positive_trace_eq_of_projection_eq _ _ (by
      rw [hSL_trace_conjugation]
      simpa [hLogDilationSL, Matrix.trace_fin_two] using
        add_pos (Real.exp_pos a) (Real.exp_pos (-a))) (by
      simpa [hLogDilationSL, Matrix.trace_fin_two] using
        add_pos (Real.exp_pos b) (Real.exp_pos (-b))) hP
  have hmul : P * hLogDilationSL a = hLogDilationSL b * P := by
    calc
      _ = (P * hLogDilationSL a * P⁻¹) * P := by group
      _ = _ := congrArg (fun C => C * P) he
  have hmat : P.val * (hLogDilationSL a).val = (hLogDilationSL b).val * P.val :=
    congrArg Subtype.val hmul
  have h01 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℝ => C 0 1) hmat
  have h10 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℝ => C 1 0) hmat
  simp [hLogDilationSL, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have hd01 : 0 < Real.exp b - Real.exp (-a) := sub_pos.mpr
    (Real.exp_lt_exp.mpr (by linarith))
  have hd10 : 0 < Real.exp a - Real.exp (-b) := sub_pos.mpr
    (Real.exp_lt_exp.mpr (by linarith))
  have hp01 : P.val 0 1 = 0 := by
    exact (mul_eq_zero.mp (show P.val 0 1 * (Real.exp b - Real.exp (-a)) = 0 by
      nlinarith only [h01])).resolve_right hd01.ne'
  have hp10 : P.val 1 0 = 0 := by
    exact (mul_eq_zero.mp (show P.val 1 0 * (Real.exp a - Real.exp (-b)) = 0 by
      nlinarith only [h10])).resolve_right hd10.ne'
  have hdet : P.val 0 0 * P.val 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hp01, hp10, zero_mul, sub_zero] using P.property
  have hk : 0 < P.val 0 0 / P.val 1 1 := by
    apply div_pos_iff.mpr
    apply mul_pos_iff.mp
    rw [hdet]
    exact zero_lt_one
  refine ⟨_, hk, fun z => ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply, hp01, hp10, Complex.ofReal_zero,
    zero_mul, zero_add, add_zero, Complex.ofReal_div]
  ring

/-- Two actual ordered raw frames for the same main word differ by one
positive scaling, even when their raw representatives have different signs. -/
theorem raw_positive_frames_scale
    (S E₁ E₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ) (q₁ q₂ p₁ m₁ p₂ m₂ : ℝ)
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hW₁ : W₁ = q₁ • S.val) (hW₂ : W₂ = q₂ • S.val)
    (hm₁ : 0 < m₁) (hgap₁ : m₁ < p₁) (hm₂ : 0 < m₂) (hgap₂ : m₂ < p₂)
    (hdiag₁ : E₁⁻¹.val * W₁ * E₁.val = !![p₁, 0; 0, m₁])
    (hdiag₂ : E₂⁻¹.val * W₂ * E₂.val = !![p₂, 0; 0, m₂]) :
    ∃ k : ℝ, 0 < k ∧ ∀ z : ℍ,
      ((E₂⁻¹ • z : ℍ) : ℂ) = (k : ℂ) * ((E₁⁻¹ • z : ℍ) : ℂ) := by
  let a := Real.log (p₁ / m₁) / 2
  let b := Real.log (p₂ / m₂) / 2
  have ha : 0 < a := div_pos (Real.log_pos ((one_lt_div hm₁).mpr hgap₁)) (by norm_num)
  have hb : 0 < b := div_pos (Real.log_pos ((one_lt_div hm₂).mpr hgap₂)) (by norm_num)
  have hclock (W : Matrix (Fin 2) (Fin 2) ℝ)
      (E : Matrix.SpecialLinearGroup (Fin 2) ℝ) (q p m : ℝ)
      (hq : q ≠ 0) (hW : W = q • S.val) (hm : 0 < m) (hgap : m < p)
      (hd : E⁻¹.val * W * E.val = !![p, 0; 0, m]) :
      realSLMobius (E⁻¹ * S * E) = realSLMobius (hLogDilationSL (Real.log (p / m) / 2)) := by
    apply realSLMobius_ext_action
    intro z
    rw [raw_parameter_frame_dilation_action W S E q p m hq hW (hm.trans hgap) hm hd]
    apply UpperHalfPlane.ext
    rw [verticalDilationSL_coe, hLogDilationSL_coe]
    congr 2
    rw [show 2 * (Real.log (p / m) / 2) = Real.log (p / m) by ring,
      Real.exp_log (div_pos (hm.trans hgap) hm)]
  have hc₁ := hclock W₁ E₁ q₁ p₁ m₁ hq₁ hW₁ hm₁ hgap₁ hdiag₁
  have hc₂ := hclock W₂ E₂ q₂ p₂ m₂ hq₂ hW₂ hm₂ hgap₂ hdiag₂
  let P := E₂⁻¹ * E₁
  have hc : realSLMobius (P * hLogDilationSL a * P⁻¹) = realSLMobius (hLogDilationSL b) := by
    calc
      _ = realSLMobius (P * (E₁⁻¹ * S * E₁) * P⁻¹) := by
        simpa only [map_mul, map_inv] using
          congrArg (fun C => realSLMobius P * C * (realSLMobius P)⁻¹) hc₁.symm
      _ = realSLMobius (E₂⁻¹ * S * E₂) := by congr 1; dsimp only [P]; group
      _ = _ := hc₂
  obtain ⟨k, hk, hscale⟩ := positive_dilation_conjugator_scale P a b ha hb hc
  refine ⟨k, hk, fun z => ?_⟩
  simpa only [P, mul_smul, smul_inv_smul] using hscale (E₁⁻¹ • z)

/-- A common change of positive frame leaves the genuine log-height
DIFFERENCE equal as a real number. No quotient by a cuff period is used. -/
theorem raw_positive_frames_log_height_difference
    (S E₁ E₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ) (q₁ q₂ p₁ m₁ p₂ m₂ : ℝ)
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hW₁ : W₁ = q₁ • S.val) (hW₂ : W₂ = q₂ • S.val)
    (hm₁ : 0 < m₁) (hgap₁ : m₁ < p₁) (hm₂ : 0 < m₂) (hgap₂ : m₂ < p₂)
    (hdiag₁ : E₁⁻¹.val * W₁ * E₁.val = !![p₁, 0; 0, m₁])
    (hdiag₂ : E₂⁻¹.val * W₂ * E₂.val = !![p₂, 0; 0, m₂]) (u v : ℍ) :
    Real.log (E₂⁻¹ • v).im - Real.log (E₂⁻¹ • u).im =
      Real.log (E₁⁻¹ • v).im - Real.log (E₁⁻¹ • u).im := by
  obtain ⟨k, hk, hscale⟩ := raw_positive_frames_scale S E₁ E₂ W₁ W₂ q₁ q₂ p₁ m₁ p₂ m₂
    hq₁ hq₂ hW₁ hW₂ hm₁ hgap₁ hm₂ hgap₂ hdiag₁ hdiag₂
  have him (z : ℍ) : (E₂⁻¹ • z).im = k * (E₁⁻¹ • z).im := by
    have h := congrArg Complex.im (hscale z)
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.coe_im] using h
  rw [him v, him u, Real.log_mul hk.ne' (E₁⁻¹ • v).im_pos.ne',
    Real.log_mul hk.ne' (E₁⁻¹ • u).im_pos.ne']
  ring

/-- The actual common perpendicular gives the positive entry branch and
its genuine normalized height, before applying the circle exponential. -/
theorem raw_parameter_commonFoot_height
    (S B E : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hS : realSLMobius S ≠ 1) (htS : 4 < (Matrix.trace S.val) ^ 2)
    (hB : realSLMobius B ≠ 1) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (u : ℍ) (N : HalfPlaneLine)
    (horthS : (hHyperbolicAxis S hS htS).OrthogonalAt N u)
    (horthB : (hHyperbolicAxis B hB htB).Orthogonal N)
    (haxes : hHyperbolicAxis S hS htS ≠ hHyperbolicAxis B hB htB)
    (W V : Matrix (Fin 2) (Fin 2) ℝ) (q r p m : ℝ)
    (hq : q ≠ 0) (hW : W = q • S.val) (hr : r ≠ 0) (hV : V = r • B.val)
    (hm : 0 < m) (hgap : m < p)
    (hdiag : E⁻¹.val * W * E.val = !![p, 0; 0, m]) :
    let C := E⁻¹.val * V * E.val
    C 1 0 ≠ 0 ∧ 0 < -C 0 1 / C 1 0 ∧
      (E⁻¹ • u).im = Real.sqrt (-C 0 1 / C 1 0) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ E⁻¹
  let D := E⁻¹ * B * E
  have hD : realSLMobius D ≠ 1 := by
    simpa only [inv_inv] using hSL_nontrivial_conjugation B E⁻¹ hB
  have htD : 4 < (Matrix.trace D.val) ^ 2 := by
    simpa only [inv_inv] using
      (show 4 < (Matrix.trace (E⁻¹ * B * (E⁻¹)⁻¹).val) ^ 2 by
        rw [hSL_trace_conjugation]
        exact htB)
  have hmain := raw_parameter_frame_main_axis_image W S E hS htS q p m hq hW
    (hm.trans hgap) hm hdiag
  have hmapB : (E⁻¹ • · : ℍ → ℍ) '' (hHyperbolicAxis B hB htB).carrier =
      (hHyperbolicAxis D hD htD).carrier :=
    actual_axis_image_of_projective_conjugacy B D E⁻¹ hB hD htB htD
      (Or.inl (by simp only [inv_inv]; rfl))
  let N' := N.realGLMap g
  have hmapN : (E⁻¹ • · : ℍ → ℍ) '' N.carrier = N'.carrier :=
    (N.realGLMap_carrier g).symm
  have horthS' : (HalfPlaneLine.vertical 0).OrthogonalAt N' (E⁻¹ • u) :=
    (hHyperbolicAxis S hS htS).orthogonalAt_isometry_image N _ _ (E⁻¹ • ·)
      (hSLIsometry E⁻¹).isometry hmain hmapN horthS
  have horthB' : (hHyperbolicAxis D hD htD).Orthogonal N' :=
    (hHyperbolicAxis B hB htB).orthogonal_isometry_image N _ _ (E⁻¹ • ·)
      (hSLIsometry E⁻¹).isometry hmapB hmapN horthB
  have haxes' : hHyperbolicAxis D hD htD ≠ HalfPlaneLine.vertical 0 := by
    intro he
    apply haxes
    apply HalfPlaneLine.carrier_injective
    apply Set.image_injective.mpr (hSLIsometry E⁻¹).injective
    change (E⁻¹ • · : ℍ → ℍ) '' (hHyperbolicAxis S hS htS).carrier =
      (E⁻¹ • · : ℍ → ℍ) '' (hHyperbolicAxis B hB htB).carrier
    rw [hmain, hmapB, he]
  change (E⁻¹.val * V * E.val) 1 0 ≠ 0 ∧ _
  rw [raw_word_parameter_conjugation_eq_smul E B V r hV]
  exact vertical_commonFoot_height_eq_raw_actual_axis D hD htD r hr
    N' (E⁻¹ • u) horthS' horthB' haxes'

end LowDimensionalTopology.Geometry.Teichmuller
