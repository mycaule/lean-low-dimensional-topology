/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCorrectedCuffMaps
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffFreeHomotopyClock

/-! On an actual intrinsic cuff, the SAME whole completed correction is
an actual translation of a complete covering line. Its orientation in the
original full curve is retained by its genuine increasing arclength clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

/-- The literal half correction on the axis is a positive dilation, with
the prescribed signed half displacement. -/
theorem bookAngularHalfCorrection_axis_dilation (θ : Width) (t : ℝ) (left c : Fin 2)
    (z : ℍ) (hz : z.re = 0) :
    bookAngularHalfCollarCorrection θ t left c z =
      verticalDilationSL (Real.exp (if c = left then -t / 2 else t / 2)) (Real.exp_pos _) • z := by
  have he : z = imaginaryAxisParam (Real.log z.im) := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · exact hz
    · exact (Real.exp_log z.im_pos).symm
  rw [he, bookAngularHalfCollarCorrection_axis_clock]
  apply UpperHalfPlane.ext
  rw [verticalDilationSL_coe, imaginaryAxisParam_coe, imaginaryAxisParam_coe, Real.exp_add]
  push_cast
  ring

set_option backward.isDefEq.respectTransparency false in
/-- An actual completed correction with its whole canonical-collar
formula translates a genuine unit covering parameter of this same cuff.
The full original increasing clock and full BV period are constructed. -/
theorem completed_cuff_correction_exists_translation
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C global) (i : Fin 3) (Q : Deck) (s : ℝ) (hs : 0 < s)
    (haxis : range (P.cuff i).curve =
      LiZhongQC.adjustProjection P.model.halfPlaneCover Q '' (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (left c : Fin 2) (H : closure P.kernel ≃ₜ closure P.kernel)
    (hH : ∀ (z : hCanonicalRegion (hLogDilationSL s))
      (hz : LiZhongQC.adjustProjection P.model.halfPlaneCover Q z ∈ closure P.kernel),
      (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover Q z, hz⟩).val =
        LiZhongQC.adjustProjection P.model.halfPlaneCover Q
          (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z)) :
    ∃ (γ : ℝ → ℍ) (κ : ℝ → ℝ) (a : ℝ),
      IsHGeodesicParam γ ∧ Continuous κ ∧ StrictMono κ ∧
      (∀ r, P.model.halfPlaneCover (γ (κ r)) = (P.cuff i).curve r) ∧
      (∀ r, κ (r + 1) = κ r + (P.cuff i).length.toReal) ∧
      (∀ r, P.model.halfPlaneCover (γ r) ∈ range (P.cuff i).curve) ∧
      ∀ r (hr : P.model.halfPlaneCover (γ r) ∈ closure P.kernel),
        (H ⟨P.model.halfPlaneCover (γ r), hr⟩).val = P.model.halfPlaneCover (γ (a + r)) := by
  let n := Matrix.SpecialLinearGroup.mapGL ℝ Q
  have hn : 0 < n.val.det := by
    simpa only [n, ← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one] using (show (0 : ℝ) < 1 from zero_lt_one)
  have hrange : range imaginaryAxisParam = (HalfPlaneLine.vertical 0).carrier := by
    ext z
    constructor
    · rintro ⟨r, rfl⟩
      rfl
    · intro hz
      refine ⟨Real.log z.im, ?_⟩
      apply UpperHalfPlane.ext
      apply Complex.ext
      · exact hz.symm
      · exact Real.exp_log z.im_pos
  have hnormal : range (normalizerGeodesic n) = (Q⁻¹ • · : ℍ → ℍ) ''
      (HalfPlaneLine.vertical 0).carrier := by
    change range ((Q⁻¹ • · : ℍ → ℍ) ∘ imaginaryAxisParam) = _
    rw [range_comp, hrange]
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine (normalizerGeodesic_isHLine n hn)
  have htrace : range (P.cuff i).curve = P.model.halfPlaneCover '' L.carrier := by
    rw [hL, hnormal, ← image_comp]
    exact haxis
  obtain ⟨γ, κ, hγ, hγrange, hκc, hκm, hproj, hper⟩ :=
    (P.cuff i).exists_arclength_coordinate_on_covering_line (P.simple i) L htrace
  let d := if c = left then -t / 2 else t / 2
  let D := verticalDilationSL (Real.exp d) (Real.exp_pos _)
  let k := Matrix.SpecialLinearGroup.mapGL ℝ (Q⁻¹ * D * Q)
  have hk (r : ℝ) : k • normalizerGeodesic n r = normalizerGeodesic n (d + r) := by
    change (Q⁻¹ * D * Q) • (Q⁻¹ • imaginaryAxisParam r) = Q⁻¹ • imaginaryAxisParam (d + r)
    simp only [mul_smul, smul_inv_smul]
    congr 1
    apply UpperHalfPlane.ext
    rw [verticalDilationSL_coe, imaginaryAxisParam_coe, imaginaryAxisParam_coe, Real.exp_add]
    push_cast
    ring
  obtain ⟨a, ha⟩ := geodesic_translation_of_normalizer k n hn d hk γ hγ.1 (hγrange.trans hL)
  have hqγ (r : ℝ) : P.model.halfPlaneCover (γ r) ∈ range (P.cuff i).curve :=
    htrace.symm ▸ mem_image_of_mem _ (hγrange ▸ mem_range_self r)
  refine ⟨γ, κ, a, hγ, hκc, hκm, hproj, hper, hqγ, ?_⟩
  intro r hr
  have hz : (Q • γ r).re = 0 := by
    have hm : γ r ∈ (Q⁻¹ • · : ℍ → ℍ) '' (HalfPlaneLine.vertical 0).carrier := by
      rw [← hnormal, ← hL, ← hγrange]
      exact mem_range_self r
    obtain ⟨z, hz, he⟩ := hm
    rw [← he, smul_inv_smul]
    exact hz
  have hzS : Q • γ r ∈ hCanonicalRegion (hLogDilationSL s) := by
    rw [hCanonicalRegion_logDilation]
    change |Real.sinh s * (Q • γ r).re| < (Q • γ r).im
    simpa only [hz, mul_zero, abs_zero] using (Q • γ r).im_pos
  have hpz : LiZhongQC.adjustProjection P.model.halfPlaneCover Q (Q • γ r) =
      P.model.halfPlaneCover (γ r) := by
    change P.model.halfPlaneCover (Q⁻¹ • (Q • γ r)) = _
    rw [inv_smul_smul]
  have hhr := hH ⟨Q • γ r, hzS⟩ (hpz.symm ▸ hr)
  have he : (H ⟨P.model.halfPlaneCover (γ r), hr⟩).val =
      LiZhongQC.adjustProjection P.model.halfPlaneCover Q
        (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c (Q • γ r)) := by
    simpa only [hpz] using hhr
  rw [he, bookAngularHalfCorrection_axis_dilation _ _ _ _ _ hz]
  change P.model.halfPlaneCover (Q⁻¹ • (D • (Q • γ r))) = _
  rw [← mul_smul, ← mul_smul]
  exact congrArg P.model.halfPlaneCover (ha r)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
