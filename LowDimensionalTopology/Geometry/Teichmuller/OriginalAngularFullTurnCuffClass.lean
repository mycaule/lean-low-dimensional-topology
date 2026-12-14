/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCuffLabelPreservation

/-! A full angular period loses its extra book-left deck shift under the
original projection. Its action on the actual full oriented global cuff is
a translation of that cuff's complete positive arclength covering clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

private theorem elementaryMap_logDilation (θ : Width) (t s : ℝ) (z : ℍ) :
    elementaryMap θ t (hLogDilationSL s • z) =
      hLogDilationSL s • elementaryMap θ t z := by
  have he (w : ℍ) : hLogDilationSL s • w =
      (⟨Real.exp (2 * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • w := by
    apply UpperHalfPlane.ext
    rw [hLogDilationSL_coe, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  rw [he, elementaryMap_pos_real_smul, ← he]

set_option backward.isDefEq.respectTransparency false in
/-- At the exact full period the two book-half corrections have the same
actual projected value as the elementary map, for every canonical point. -/
theorem originalCuff_fullTurn_book_projection
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (left c : Fin 2) (z : ℍ) (hz : z ∈ hCanonicalRegion (hLogDilationSL s)) :
    LiZhongQC.adjustProjection M.halfPlaneCover Q
        (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) (2 * s) left c z) =
      LiZhongQC.adjustProjection M.halfPlaneCover Q
        (elementaryMap (canonicalBandWidth s hs) (-(2 * s)) z) := by
  classical
  by_cases hc : c = left
  · have hD (w : ℍ) : verticalDilationSL (Real.exp (-(2 * s))) (Real.exp_pos _) • w =
        hLogDilationSL (-s) • w := by
      apply UpperHalfPlane.ext
      rw [verticalDilationSL_coe, hLogDilationSL_coe]
      congr 2
      ring
    have he : bookAngularHalfCollarCorrection (canonicalBandWidth s hs) (2 * s) left c z =
        hLogDilationSL (-s) • elementaryMap (canonicalBandWidth s hs) (-(2 * s)) z := by
      rw [bookAngularHalfCorrection_eq_raw_parameter]
      simp only [angularBookChartTransition, ite_eq_left hc]
      rw [hD, elementaryMap_logDilation]
    have hz' := (elementaryMap_mem_canonical_strip_iff (canonicalBandWidth s hs)
      (-(2 * s)) s z).mpr hz
    have hw : bookAngularHalfCollarCorrection (canonicalBandWidth s hs) (2 * s) left c z ∈
        hCanonicalRegion (hLogDilationSL s) :=
      (bookAngularCanonicalStripHomeomorph (canonicalBandWidth s hs) (2 * s) s left c ⟨z, hz⟩).property
    apply Eq.symm
    apply (originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA _ hz' _ hw).mpr
    refine ⟨-1, ?_⟩
    simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using he
  · simp only [bookAngularHalfCorrection_eq_raw_parameter, angularBookChartTransition,
      ite_eq_right hc, one_smul]

private theorem elementaryMap_fullTurn_axis (θ : Width) (s : ℝ) (z : ℍ) (hz : z.re = 0) :
    elementaryMap θ (-(2 * s)) z = verticalDilationSL (Real.exp s) (Real.exp_pos _) • z := by
  have he : z = imaginaryAxisParam (Real.log z.im) := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · exact hz
    · exact (Real.exp_log z.im_pos).symm
  rw [he, elementaryMap_imaginaryAxisParam]
  apply UpperHalfPlane.ext
  rw [verticalDilationSL_coe, imaginaryAxisParam_coe, imaginaryAxisParam_coe]
  have hr : Real.log z.im - -(2 * s) / 2 = s + Real.log z.im := by ring
  rw [hr, Real.exp_add]
  push_cast
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The full angular map retains the original global cuff's oriented free
class, with its literal original parametrization and full BV period. -/
theorem originalCuff_fullTurn_freelyHomotopic
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (C : X ≃ₜ X)
    (hC : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q
          (elementaryMap (canonicalBandWidth s hs) (-(2 * s)) z)) :
    LiZhongQC.FreelyHomotopic ⟨C q.toLoop.1, q.toLoop.2.map C.continuous⟩ q.toLoop := by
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
  have htrace : range q.curve = M.halfPlaneCover '' L.carrier := by
    rw [hL, hnormal, ← image_comp]
    exact originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA
  obtain ⟨γ, κ, hγ, hγrange, hκc, hκm, hproj, hper⟩ :=
    q.exists_arclength_coordinate_on_covering_line hq L htrace
  let D := verticalDilationSL (Real.exp s) (Real.exp_pos _)
  let B := Q⁻¹ * D * Q
  let k := Matrix.SpecialLinearGroup.mapGL ℝ B
  have hk (r : ℝ) : k • normalizerGeodesic n r = normalizerGeodesic n (s + r) := by
    change (Q⁻¹ * D * Q) • (Q⁻¹ • imaginaryAxisParam r) = Q⁻¹ • imaginaryAxisParam (s + r)
    simp only [mul_smul, smul_inv_smul]
    congr 1
    apply UpperHalfPlane.ext
    rw [verticalDilationSL_coe, imaginaryAxisParam_coe, imaginaryAxisParam_coe, Real.exp_add]
    push_cast
    ring
  obtain ⟨a, ha⟩ := geodesic_translation_of_normalizer k n hn s hk γ hγ.1 (hγrange.trans hL)
  have hline (r : ℝ) : hSLIsometry B (γ r) = γ (a + r) := ha r
  have hCγ (r : ℝ) : C (M.halfPlaneCover (γ r)) = M.halfPlaneCover (γ (a + r)) := by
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
    have hpz : LiZhongQC.adjustProjection M.halfPlaneCover Q (Q • γ r) =
        M.halfPlaneCover (γ r) := by
      change M.halfPlaneCover (Q⁻¹ • (Q • γ r)) = _
      rw [inv_smul_smul]
    have hh := hC (Q • γ r) hzS
    rw [hpz, elementaryMap_fullTurn_axis _ _ _ hz] at hh
    change C (M.halfPlaneCover (γ r)) = M.halfPlaneCover (Q⁻¹ • (D • (Q • γ r))) at hh
    rw [← mul_smul, ← mul_smul] at hh
    exact hh.trans (congrArg M.halfPlaneCover (ha r))
  obtain ⟨τ, hτ, _hτmono, hτperiod, hτcoord, _hτpoint⟩ :=
    q.exists_translation_clock hκc hκm hper (hSLIsometry B) a hline
  apply q.mappedLoop_freelyHomotopic_of_positive_clock C τ hτ hτperiod
  intro r
  rw [← hproj, hCγ, ← hτcoord, hproj]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
