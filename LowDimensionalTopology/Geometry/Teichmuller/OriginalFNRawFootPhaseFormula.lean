/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.HyperbolicAnalyticParameterAction
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNWordAnalyticParameters
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCommonFootConjugation
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.TransversalLengths

/-! The original full BV phase is the explicit positive square-root and
logarithmic formula in the SAME raw main and neighboring matrix entries.
All axis and period facts are derived from the actual given frame and
full covering period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic Mobius Fuchsian

/-- The actual constructed raw parameter frame maps the SAME main axis
onto the imaginary axis. The raw scalar can have either sign. -/
theorem raw_parameter_frame_main_axis_image
    (W : Matrix (Fin 2) (Fin 2) ℝ) (S E : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hS : realSLMobius S ≠ 1) (htS : 4 < (Matrix.trace S.val) ^ 2)
    (q p m : ℝ) (hq : q ≠ 0) (hW : W = q • S.val) (hp : 0 < p) (hm : 0 < m)
    (hdiag : E⁻¹.val * W * E.val = !![p, 0; 0, m]) :
    (E⁻¹ • · : ℍ → ℍ) '' (hHyperbolicAxis S hS htS).carrier =
      (HalfPlaneLine.vertical 0).carrier := by
  let B := E⁻¹ * S * E
  have hB : realSLMobius B ≠ 1 := by
    simpa only [inv_inv] using hSL_nontrivial_conjugation S E⁻¹ hS
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by
    change 4 < (Matrix.trace (E⁻¹ * S * E).val) ^ 2
    simpa only [inv_inv] using
      (show 4 < (Matrix.trace (E⁻¹ * S * (E⁻¹)⁻¹).val) ^ 2 by rwa [hSL_trace_conjugation])
  have hact := raw_parameter_frame_dilation_action W S E q p m hq hW hp hm hdiag
  have hinv : (B • · : ℍ → ℍ) '' (HalfPlaneLine.vertical 0).carrier =
      (HalfPlaneLine.vertical 0).carrier := by
    rw [show (B • · : ℍ → ℍ) = (verticalDilationSL (p / m) (div_pos hp hm) • ·) from funext hact]
    exact verticalDilationSL_axis_image (p / m) (div_pos hp hm)
  have haxis := hHyperbolicAxis_unique_invariant B hB htB (HalfPlaneLine.vertical 0) hinv
  exact (actual_axis_image_of_projective_conjugacy S B E⁻¹ hS hB htS htB
    (Or.inl (by simp only [inv_inv]; rfl))).trans (congrArg HalfPlaneLine.carrier haxis.symm)

/-- The complete literal original BV phase equals the square-root entry
formula of the actual two fixed neighboring words in the given main
frame. Its denominators and positive branches follow from actual feet. -/
theorem original_cuff_phase_eq_raw_neighbor_formula
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (cuff : OriginalClosedGeodesic M)
    (hcuff : Function.Injective (cuff.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hpΓ : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (S E : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hSΓ : S ∈ Γ)
    (hS : realSLMobius S ≠ 1) (htS : 4 < (Matrix.trace S.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover S cuff.toLoop)
    (B : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : ∀ s, realSLMobius (B s) ≠ 1) (htB : ∀ s, 4 < (Matrix.trace (B s).val) ^ 2)
    (c : Fin 2 → range cuff.curve) (u : Fin 2 → ℍ) (N : Fin 2 → HalfPlaneLine)
    (hu : ∀ s, M.halfPlaneCover (u s) = (c s).val)
    (horthS : ∀ s, (hHyperbolicAxis S hS htS).OrthogonalAt (N s) (u s))
    (horthB : ∀ s, (hHyperbolicAxis (B s) (hB s) (htB s)).Orthogonal (N s))
    (haxes : ∀ s, hHyperbolicAxis S hS htS ≠ hHyperbolicAxis (B s) (hB s) (htB s))
    (W : Matrix (Fin 2) (Fin 2) ℝ) (V : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (q : ℝ) (r : Fin 2 → ℝ) (p m : ℝ)
    (hq : q ≠ 0) (hW : W = q • S.val) (hr : ∀ s, r s ≠ 0)
    (hV : ∀ s, V s = r s • (B s).val) (hm : 0 < m) (hgap : m < p)
    (hdiag : E⁻¹.val * W * E.val = !![p, 0; 0, m]) :
    let C := fun s => E⁻¹.val * V s * E.val
    0 < Real.log (p / m) ∧
      (∀ s, C s 1 0 ≠ 0 ∧ 0 < -C s 0 1 / C s 1 0) ∧
      originalCuffTwistPhase cuff hcuff (c 0) (c 1) =
        Circle.exp (2 * Real.pi / Real.log (p / m) *
          (Real.log (Real.sqrt (-C 1 0 1 / C 1 1 0)) -
            Real.log (Real.sqrt (-C 0 0 1 / C 0 1 0)))) := by
  let C := fun s => E⁻¹.val * V s * E.val
  let g := Matrix.SpecialLinearGroup.mapGL ℝ E⁻¹
  have hg : 0 < g.val.det := by
    simpa only [g, ← Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.SpecialLinearGroup.det_mapGL, Units.val_one] using (zero_lt_one : (0 : ℝ) < 1)
  have hmain := raw_parameter_frame_main_axis_image W S E hS htS q p m hq hW (hm.trans hgap) hm hdiag
  let D (s : Fin 2) := E⁻¹ * B s * E
  have hD (s : Fin 2) : realSLMobius (D s) ≠ 1 := by
    simpa only [inv_inv] using hSL_nontrivial_conjugation (B s) E⁻¹ (hB s)
  have htD (s : Fin 2) : 4 < (Matrix.trace (D s).val) ^ 2 := by
    simpa only [inv_inv] using
      (show 4 < (Matrix.trace (E⁻¹ * B s * (E⁻¹)⁻¹).val) ^ 2 by
        rw [hSL_trace_conjugation]
        exact htB s)
  have hmapB (s : Fin 2) : (E⁻¹ • · : ℍ → ℍ) ''
      (hHyperbolicAxis (B s) (hB s) (htB s)).carrier =
        (hHyperbolicAxis (D s) (hD s) (htD s)).carrier :=
    actual_axis_image_of_projective_conjugacy (B s) (D s) E⁻¹ (hB s) (hD s) (htB s) (htD s)
      (Or.inl (by simp only [inv_inv]; rfl))
  let N' (s : Fin 2) := (N s).realGLMap g
  have hmapN (s : Fin 2) : (E⁻¹ • · : ℍ → ℍ) '' (N s).carrier = (N' s).carrier :=
    ((N s).realGLMap_carrier g).symm
  have horthS' (s : Fin 2) : (HalfPlaneLine.vertical 0).OrthogonalAt (N' s) (E⁻¹ • u s) :=
    (hHyperbolicAxis S hS htS).orthogonalAt_isometry_image (N s) _ _ (E⁻¹ • ·)
      (hSLIsometry E⁻¹).isometry hmain (hmapN s) (horthS s)
  have horthB' (s : Fin 2) : (hHyperbolicAxis (D s) (hD s) (htD s)).Orthogonal (N' s) :=
    (hHyperbolicAxis (B s) (hB s) (htB s)).orthogonal_isometry_image (N s) _ _ (E⁻¹ • ·)
      (hSLIsometry E⁻¹).isometry (hmapB s) (hmapN s) (horthB s)
  have haxes' (s : Fin 2) : hHyperbolicAxis (D s) (hD s) (htD s) ≠ HalfPlaneLine.vertical 0 := by
    intro he
    apply haxes s
    apply HalfPlaneLine.carrier_injective
    apply Set.image_injective.mpr (hSLIsometry E⁻¹).injective
    change (E⁻¹ • · : ℍ → ℍ) '' (hHyperbolicAxis S hS htS).carrier =
      (E⁻¹ • · : ℍ → ℍ) '' (hHyperbolicAxis (B s) (hB s) (htB s)).carrier
    rw [hmain, hmapB, he]
  have hformula (s : Fin 2) : C s 1 0 ≠ 0 ∧ 0 < -C s 0 1 / C s 1 0 ∧
      (E⁻¹ • u s).im = Real.sqrt (-C s 0 1 / C s 1 0) := by
    have hraw : C s = r s • (D s).val := raw_word_parameter_conjugation_eq_smul E (B s) (V s) (r s) (hV s)
    rw [hraw]
    exact vertical_commonFoot_height_eq_raw_actual_axis (D s) (hD s) (htD s) (r s) (hr s)
      (N' s) (E⁻¹ • u s) (horthS' s) (horthB' s) (haxes' s)
  obtain ⟨hT, hact⟩ := raw_parameter_frame_normalizer_period W S E q p m hq hW hm hgap hdiag
  have hlength := (cuff.full_period_of_raw_parameter_frame hpΓ S E hSΓ hS htS hcov
    W q p m hq hW hm hgap hdiag).1
  have hz (s : Fin 2) : (g • u s).re = 0 := (horthS' s).1
  have hphase := cuff.twistPhase_eq_log_height_of_covers hcuff hpΓ S hSΓ hS htS hcov
    g hg (Real.log (p / m)) hT hact (c 0) (c 1) (u 0) (u 1) (hz 0) (hz 1) (hu 0) (hu 1)
  refine ⟨hT, fun s => ⟨(hformula s).1, (hformula s).2.1⟩, ?_⟩
  rw [← hlength] at hphase
  change originalCuffTwistPhase cuff hcuff (c 0) (c 1) =
    Circle.exp (2 * Real.pi / Real.log (p / m) *
      (Real.log (Real.sqrt (-C 1 0 1 / C 1 1 0)) - Real.log (Real.sqrt (-C 0 0 1 / C 0 1 0))))
  change originalCuffTwistPhase cuff hcuff (c 0) (c 1) =
    Circle.exp (2 * Real.pi / Real.log (p / m) *
      (Real.log (E⁻¹ • u 1).im - Real.log (E⁻¹ • u 0).im)) at hphase
  rw [(hformula 1).2.2, (hformula 0).2.2] at hphase
  exact hphase

end LowDimensionalTopology.Geometry.Teichmuller
