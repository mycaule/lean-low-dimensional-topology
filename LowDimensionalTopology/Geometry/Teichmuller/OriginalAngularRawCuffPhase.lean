/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawRegionIsometry
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCuffAxisTranslation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffTraceLocalIsometryTransport

/-! The SAME original raw QC marking preserves every ordered full-BV
phase on its twisted global cuff. One native SL matrix on the whole
canonical strip determines the full-axis square; the elementary half
clock is a constant shift. No copywise target-foot comparison is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface}
variable (q : OriginalClosedGeodesic M)
variable (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
variable {Γ : Subgroup Deck}
variable (hp : let := R.toRiemannAtlas.toChartedSpace;
  LiZhongQC.IsUniformization Γ M.halfPlaneCover)
variable (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
variable (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
variable (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
variable (S : LiZhongQC.ClosedRS.{0}) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ) (t : ℝ)
variable (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
  (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
variable (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
  (Γ.map (MulAut.conj Q).toMonoidHom) F)
  (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))

include hq hp hAΓ hcov hQA hF hU in
/-- The literal raw marking has one genuine native SL square on a full
covering line of the same original global cuff. Its whole clock and period
are unchanged, despite the nonconformal angular map away from that line. -/
theorem originalCuff_raw_marking_exists_axis_realSL
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) :
    ∃ (L : HalfPlaneLine) (B : Deck),
      range q.curve = M.halfPlaneCover '' L.carrier ∧
      ∀ z ∈ L.carrier, N.halfPlaneCover (B • z) = m (M.halfPlaneCover z) := by
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  obtain ⟨C, hC⟩ := originalCuff_raw_strip_exists_native_realSL q hq hp A Q s hs hAΓ hcov hQA
    S m F t hF hU N
  let D := verticalDilationSL (Real.exp (-t / 2)) (Real.exp_pos _)
  let L := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹)
  have hL : L.carrier = (fun z : ℍ => Q⁻¹ • z) '' (HalfPlaneLine.vertical 0).carrier := by
    simpa only [Matrix.SpecialLinearGroup.mapGL_smul] using
      (HalfPlaneLine.vertical 0).realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹)
  have haxis : range q.curve = M.halfPlaneCover '' L.carrier := by
    rw [hL, ← image_comp]
    exact q.trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA
  have hshift (z : ℍ) (hz : z.re = 0) : elementaryMap θ t z = D • z := by
    have hh := bookAngularHalfCorrection_axis_dilation θ (-t) 0 1 z hz
    change elementaryMap θ (- -t) z =
      verticalDilationSL (Real.exp (-t / 2)) (Real.exp_pos _) • z at hh
    simpa only [neg_neg] using hh
  refine ⟨L, C * D * Q, haxis, ?_⟩
  intro u hu
  rw [hL] at hu
  obtain ⟨z, hz, rfl⟩ := hu
  have hz0 : z.re = 0 := hz
  have hzS : z ∈ hCanonicalRegion (hLogDilationSL s) := by
    rw [hCanonicalRegion_logDilation]
    change |Real.sinh s * z.re| < z.im
    simpa only [hz0, mul_zero, abs_zero] using z.im_pos
  have hztS : elementaryMap θ t z ∈ hCanonicalRegion (hLogDilationSL s) :=
    (elementaryMap_mem_canonical_strip_iff θ t s z).mpr hzS
  calc
    _ = N.halfPlaneCover (C • (D • z)) := by simp only [mul_smul, smul_inv_smul]
    _ = N.halfPlaneCover (C • elementaryMap θ t z) := by rw [hshift z hz]
    _ = angularRawChartMap pQ m θ t 1 (elementaryMap θ t z) := hC _ hztS
    _ = m (pQ z) := by
      change m (pQ (elementaryMap θ (-t) (elementaryMap θ t z))) = _
      rw [(elementaryMap_inverse_continuous θ t).2.1]
    _ = _ := rfl

include hq hp hAΓ hcov hQA hF hU in
/-- The actual raw marking on the original global cuff preserves its
full BV length and ALL ordered foot phases in the same oriented full free
class. No target phase, target clock, or copywise comparison is assumed. -/
theorem originalCuff_raw_marking_full_phase
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) (r : OriginalClosedGeodesic N)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → S.carrier))
    (hfree : LiZhongQC.FreelyHomotopic
      ⟨m q.toLoop.1, q.toLoop.2.map m.continuous⟩ r.toLoop) :
    r.length = q.length ∧ ∃ T : range q.curve ≃ₜ range r.curve,
      (∀ c, (T c).val = m c.val) ∧
      ∀ c₀ c₁, originalCuffTwistPhase r hr (T c₀) (T c₁) =
        originalCuffTwistPhase q hq c₀ c₁ := by
  obtain ⟨L, B, haxis, hB⟩ := originalCuff_raw_marking_exists_axis_realSL q hq hp
    A Q s hs hAΓ hcov hQA S m F t hF hU N
  let f : C(range q.curve, S.carrier) :=
    ⟨fun c => m c.val, m.continuous.comp continuous_subtype_val⟩
  have hfi : Function.Injective f := fun _ _ h => Subtype.ext (m.injective h)
  have hfcov : ∀ z (hz : z ∈ L.carrier), N.halfPlaneCover (B • z) =
      f ⟨M.halfPlaneCover z, haxis.symm ▸ ⟨z, hz, rfl⟩⟩ := fun z hz => hB z hz
  have hffree : LiZhongQC.FreelyHomotopic (originalCuffTraceLoop q f) r.toLoop :=
    LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_of_eq (fun _ => rfl)) hfree
  exact originalCuffTwistPhase_of_trace_covering_realSL_freeClass q r hq hr L haxis B f hfi hfcov hffree

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
