/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularHalfCollarCorrections
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedAxisOrientation

/-! The actual two half-collar corrections, assigned using the original
book-left copy, have exactly the signed relative full axis displacement.
Their moved feet are actual points on the same original cuff and their
full BV phase changes by the corresponding signed angular increment.
No target selected-seam identification is asserted by this calculation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Assign the actual left and right inverse corrections to their original
intrinsic copy labels. -/
def bookAngularHalfCollarCorrection (θ : Width) (t : ℝ) (left c : Fin 2) : ℍ ≃ₜ ℍ :=
  if c = left then leftAngularHalfCollarCorrection θ t else rightAngularHalfCollarCorrection θ t

/-- The literal clock on each specified side, with the book's shear sign. -/
theorem bookAngularHalfCollarCorrection_axis_clock
    (θ : Width) (t r : ℝ) (left c : Fin 2) :
    bookAngularHalfCollarCorrection θ t left c (imaginaryAxisParam r) =
      imaginaryAxisParam (r + (if c = left then -t / 2 else t / 2)) := by
  classical
  by_cases h : c = left
  · simp only [bookAngularHalfCollarCorrection, ite_eq_left h,
      leftAngularHalfCollarCorrection_axis_clock]
    congr 1
    ring
  · simp only [bookAngularHalfCollarCorrection, ite_eq_right h,
      rightAngularHalfCollarCorrection_axis_clock]

/-- For arbitrary actual lifted axis feet, their relative logarithmic
height changes by `t` when copy zero is left, and by `-t` when copy one is
left. This is the source of the original signed FN angular parameter. -/
theorem bookAngularHalfCollarCorrection_log_height_difference
    (θ : Width) (t : ℝ) (left : Fin 2) (v : Fin 2 → ℍ) (hv : ∀ c, (v c).re = 0) :
    Real.log (bookAngularHalfCollarCorrection θ t left 1 (v 1)).im -
        Real.log (bookAngularHalfCollarCorrection θ t left 0 (v 0)).im =
      (Real.log (v 1).im - Real.log (v 0).im) + (if left = 0 then 1 else -1) * t := by
  have hparam (c : Fin 2) : imaginaryAxisParam (Real.log (v c).im) = v c := by
    apply UpperHalfPlane.ext_re_im
    · simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re] using (hv c).symm
    · exact Real.exp_log (v c).im_pos
  have hlog (c : Fin 2) : Real.log (bookAngularHalfCollarCorrection θ t left c (v c)).im =
      Real.log (v c).im + (if c = left then -t / 2 else t / 2) := by
    rw [← hparam c, bookAngularHalfCollarCorrection_axis_clock]
    simp only [imaginaryAxisParam, UpperHalfPlane.mk_im, Real.log_exp]
  rw [hlog 1, hlog 0]
  fin_cases left <;> norm_num <;> ring

/-- The two corrected feet are actual points of the same original full
cuff. Their original BV phase has exactly the signed angular increment.
The cuff clock and full BV length are not replaced by a primitive clock. -/
theorem originalCuff_exists_half_corrected_feet_phase
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (left : Fin 2) (c : Fin 2 → range q.curve) (v : Fin 2 → ℍ)
    (hv : ∀ i, LiZhongQC.adjustProjection M.halfPlaneCover Q (v i) = (c i).val)
    (haxis : ∀ i, (v i).re = 0) (t : ℝ) :
    ∃ c' : Fin 2 → range q.curve,
      (∀ i, (c' i).val = LiZhongQC.adjustProjection M.halfPlaneCover Q
        (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left i (v i))) ∧
      originalCuffTwistPhase q hq (c' 0) (c' 1) =
        originalCuffTwistPhase q hq (c 0) (c 1) *
          Circle.exp ((if left = 0 then 1 else -1) * (2 * Real.pi / q.length.toReal) * t) := by
  let := R.toRiemannAtlas.toChartedSpace
  let θ := canonicalBandWidth s hs
  let w (i : Fin 2) := bookAngularHalfCollarCorrection θ t left i (v i)
  have hparam (i : Fin 2) : imaginaryAxisParam (Real.log (v i).im) = v i := by
    apply UpperHalfPlane.ext_re_im
    · simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re] using (haxis i).symm
    · exact Real.exp_log (v i).im_pos
  have hwaxis (i : Fin 2) : (w i).re = 0 := by
    dsimp only [w]
    rw [← hparam i, bookAngularHalfCollarCorrection_axis_clock]
    rfl
  have htrace := q.trace_eq_normalized_vertical_image hp A Q s hs hA hcov hQA
  let c' (i : Fin 2) : range q.curve :=
    ⟨LiZhongQC.adjustProjection M.halfPlaneCover Q (w i), htrace.symm.le ⟨w i, hwaxis i, rfl⟩⟩
  obtain ⟨κ, hκc, hκm, _hκs, hproj, hper⟩ :=
    original_positive_normalized_cuff_clock q hp A Q s hs hA hcov hQA
  let n := Matrix.SpecialLinearGroup.mapGL ℝ Q
  have hn : 0 < n.val.det := by
    simpa only [n, ← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one] using (show (0 : ℝ) < 1 from zero_lt_one)
  have hphase (a : Fin 2 → range q.curve) (u : Fin 2 → ℍ)
      (huaxis : ∀ i, (u i).re = 0)
      (hu : ∀ i, LiZhongQC.adjustProjection M.halfPlaneCover Q (u i) = (a i).val) :
      originalCuffTwistPhase q hq (a 0) (a 1) = Circle.exp
        (2 * Real.pi / q.length.toReal * (Real.log (u 1).im - Real.log (u 0).im)) := by
    have hh := originalCuffTwistPhase_of_normalized_native_feet q hq n hn hκc hκm hproj hper
      (a 0) (a 1) (Q⁻¹ • u 0) (Q⁻¹ • u 1)
      (by simpa only [n, Matrix.SpecialLinearGroup.mapGL_smul, smul_inv_smul] using huaxis 0)
      (by simpa only [n, Matrix.SpecialLinearGroup.mapGL_smul, smul_inv_smul] using huaxis 1)
      (hu 0) (hu 1)
    simpa only [n, Matrix.SpecialLinearGroup.mapGL_smul, smul_inv_smul] using hh
  refine ⟨c', fun _ => rfl, ?_⟩
  rw [hphase c' w hwaxis (fun _ => rfl), hphase c v haxis hv,
    bookAngularHalfCollarCorrection_log_height_difference θ t left v haxis]
  rw [mul_add, Circle.exp_add]
  congr 2
  ring

/-- The actual original seam feet, in every prescribed positive full-cuff
frame, supply the precise signed BV phase after the two elementary
half-collar corrections. The left label and both original seam lifts are
constructed; no side or chosen-foot certificate is an additional input. -/
theorem OriginalFNRealization.exists_left_seam_half_corrected_phase
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (j : Fin (3 * g - 3)) (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let := R.toRiemannAtlas.toChartedSpace
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let θ := canonicalBandWidth s hs
    ∃ (b : Fin 2) (v : Fin 2 → C(unitInterval, ℍ)),
      OriginalFNCopyLeftGerm D j b ∧
      (∀ c u, pQ (v c u) =
        (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve u)) ∧
      (∀ c, (v c 0).re = 0) ∧
      (∀ c, (∃ δ : ℝ, 0 < δ ∧ ∀ u : unitInterval,
        0 < (u : ℝ) → (u : ℝ) < δ → (v c u).re < 0) ↔ c = b) ∧
      ∀ t : ℝ, ∃ c' : Fin 2 → range (D.cuff j).curve,
        (∀ c, (c' c).val = pQ (bookAngularHalfCollarCorrection θ t b c (v c 0))) ∧
        originalCuffTwistPhase (D.cuff j) (D.simple j) (c' 0) (c' 1) =
          D.phase j * Circle.exp ((if b = 0 then 1 else -1) *
            (2 * Real.pi / (D.cuff j).length.toReal) * t) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨b, hb, _hunique⟩ := D.existsUnique_copyLeftGerm j
  choose v hv haxis using fun c : Fin 2 =>
    D.exists_seam_lift_in_positive_cuff_frame j hp A Q s hs hA hcov hQA c
  refine ⟨b, v, hb, hv, haxis, ?_, ?_⟩
  · intro c
    exact hb Γ hp A Q s hs hA hcov hQA c (v c) (hv c) (haxis c)
  · intro t
    exact originalCuff_exists_half_corrected_feet_phase (D.cuff j) (D.simple j)
      hp A Q s hs hA hcov hQA b (fun c => D.foot (j, c)) (fun c => v c 0)
      (fun c => hv c 0) haxis t

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
