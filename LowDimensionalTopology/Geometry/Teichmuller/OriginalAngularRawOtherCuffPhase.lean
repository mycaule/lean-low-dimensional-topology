/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawCuffPhase
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularOtherCuffStraightness

/-! The SAME raw angular marking preserves every full BV ordered phase
on each other simple disjoint global cuff. Its actual complete canonical
collar misses the angular support; a native isometry on that collar is
produced from the original raw exterior charts. -/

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
variable (q r : OriginalClosedGeodesic M)
variable (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
variable (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
variable (hdisj : Disjoint (range q.curve) (range r.curve))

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

include hq hr hdisj hp hAΓ hcov hQA hF hU in
/-- The whole native covering line of any other disjoint cuff has a
single SL comparison for the original raw marking, supplied from a whole
canonical collar contained in its actual exterior chart domain. -/
theorem originalOtherCuff_raw_marking_exists_axis_realSL
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) :
    ∃ (L : HalfPlaneLine) (B : Deck),
      range r.curve = M.halfPlaneCover '' L.carrier ∧
      ∀ z ∈ L.carrier, N.halfPlaneCover (B • z) = m (M.halfPlaneCover z) := by
  let := R.toRiemannAtlas.toChartedSpace
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  obtain ⟨Ar, hArΓ, hcovr, hAr, htr⟩ := r.exists_actual_hyperbolic_cover hp
  obtain ⟨Qr, sr, hsr, hQr⟩ := realSLMobius_hyperbolic_positive_log_normal_form Ar
    ((realSLMobius_hyperbolic_iff Ar hAr).mpr htr)
  let pQr := LiZhongQC.adjustProjection M.halfPlaneCover Qr
  let V := hCanonicalRegion (hLogDilationSL sr)
  have hoV : IsOpen V := by
    change IsOpen (hCanonicalRegion (hLogDilationSL sr))
    rw [hCanonicalRegion_logDilation]
    exact isOpen_lt ((continuous_const.mul UpperHalfPlane.continuous_re).abs) UpperHalfPlane.continuous_im
  have hnV : V.Nonempty := by
    refine ⟨imaginaryAxisParam 0, ?_⟩
    change imaginaryAxisParam 0 ∈ hCanonicalRegion (hLogDilationSL sr)
    rw [hCanonicalRegion_logDilation]
    change |Real.sinh sr * (imaginaryAxisParam 0).re| < (imaginaryAxisParam 0).im
    simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re, mul_zero, abs_zero] using
      (imaginaryAxisParam 0).im_pos
  have hCsub : pQ '' closedCanonicalSlopeBand s ⊆
      q.tubularNeighborhood (collarHalfWidth q.length.toReal) := by
    rw [← originalCuff_normalized_strip_image q hp A Q s hs hAΓ hcov hQA]
    exact image_mono (closedCanonicalSlopeBand_subset_strip s)
  have hrtube (z : ℍ) (hz : z ∈ V) :
      pQr z ∈ r.tubularNeighborhood (collarHalfWidth r.length.toReal) := by
    rw [← originalCuff_normalized_strip_image r hp Ar Qr sr hsr hArΓ hcovr hQr]
    exact ⟨z, hz, rfl⟩
  have hframe (z : ℍ) : pQ ((Q * Qr⁻¹) • z) = pQr z := by
    change M.halfPlaneCover (Q⁻¹ • ((Q * Qr⁻¹) • z)) = M.halfPlaneCover (Qr⁻¹ • z)
    rw [mul_smul, inv_smul_smul]
  have hdom (z : ℍ) (hz : z ∈ V) : (Q * Qr⁻¹) • z ∈ angularChartDomain pQ s 0 := by
    change pQ ((Q * Qr⁻¹) • z) ∉ pQ '' closedCanonicalSlopeBand s
    rw [hframe]
    exact fun h => disjoint_left.mp
      (q.disjoint_tubularNeighborhood_collarHalfWidth r hq hr hdisj) (hCsub h) (hrtube z hz)
  obtain ⟨C, hC⟩ := originalCuff_raw_region_exists_native_realSL q hq hp A Q s hs hAΓ hcov hQA
    S m F t hF hU N 0 (Q * Qr⁻¹) hoV (canonical_log_strip_hConvex sr hsr) hnV hdom
  let L := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ Qr⁻¹)
  have hL : L.carrier = (fun z : ℍ => Qr⁻¹ • z) '' (HalfPlaneLine.vertical 0).carrier := by
    simpa only [Matrix.SpecialLinearGroup.mapGL_smul] using
      (HalfPlaneLine.vertical 0).realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ Qr⁻¹)
  have haxis : range r.curve = M.halfPlaneCover '' L.carrier := by
    rw [hL, ← image_comp]
    exact r.trace_eq_normalized_vertical_image hp Ar Qr sr hsr hArΓ hcovr hQr
  refine ⟨L, C * Qr, haxis, ?_⟩
  intro u hu
  rw [hL] at hu
  obtain ⟨z, hz, rfl⟩ := hu
  have hz0 : z.re = 0 := hz
  have hzV : z ∈ V := by
    change z ∈ hCanonicalRegion (hLogDilationSL sr)
    rw [hCanonicalRegion_logDilation]
    change |Real.sinh sr * z.re| < z.im
    simpa only [hz0, mul_zero, abs_zero] using z.im_pos
  calc
    _ = N.halfPlaneCover (C • z) := by rw [mul_smul, smul_inv_smul]
    _ = angularRawChartMap pQ m (canonicalBandWidth s hs) t 0 ((Q * Qr⁻¹) • z) := hC _ hzV
    _ = m (pQr z) := by change m (pQ ((Q * Qr⁻¹) • z)) = _; rw [hframe]
    _ = _ := rfl

include hq hr hdisj hp hAΓ hcov hQA hF hU in
/-- The actual raw marking preserves the full length and ALL ordered
foot phases of every other simple disjoint original global cuff. -/
theorem originalOtherCuff_raw_marking_full_phase
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) (rTarget : OriginalClosedGeodesic N)
    (hTarget : Function.Injective (rTarget.periodic.lift : AddCircle (1 : ℝ) → S.carrier))
    (hfree : LiZhongQC.FreelyHomotopic
      ⟨m r.toLoop.1, r.toLoop.2.map m.continuous⟩ rTarget.toLoop) :
    rTarget.length = r.length ∧ ∃ T : range r.curve ≃ₜ range rTarget.curve,
      (∀ c, (T c).val = m c.val) ∧
      ∀ c₀ c₁, originalCuffTwistPhase rTarget hTarget (T c₀) (T c₁) =
        originalCuffTwistPhase r hr c₀ c₁ := by
  obtain ⟨L, B, haxis, hB⟩ := originalOtherCuff_raw_marking_exists_axis_realSL q r hq hr hdisj hp
    A Q s hs hAΓ hcov hQA S m F t hF hU N
  let f : C(range r.curve, S.carrier) :=
    ⟨fun c => m c.val, m.continuous.comp continuous_subtype_val⟩
  have hfi : Function.Injective f := fun _ _ h => Subtype.ext (m.injective h)
  have hfcov : ∀ z (hz : z ∈ L.carrier), N.halfPlaneCover (B • z) =
      f ⟨M.halfPlaneCover z, haxis.symm ▸ ⟨z, hz, rfl⟩⟩ := fun z hz => hB z hz
  have hffree : LiZhongQC.FreelyHomotopic (originalCuffTraceLoop r f) rTarget.toLoop :=
    LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_of_eq (fun _ => rfl)) hfree
  exact originalCuffTwistPhase_of_trace_covering_realSL_freeClass
    r rTarget hr hTarget L haxis B f hfi hfcov hffree

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
