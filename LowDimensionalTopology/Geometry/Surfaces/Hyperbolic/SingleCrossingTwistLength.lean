module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.IntersectingCoverProductLength
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.EquivariantAxisUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularOnCutHolonomy

/-!
# A one-crossing angular twist has a uniform length lower bound

The estimate is for the actual deformed holonomy. It applies to either sign
of crossing and every real angular time, including zero. In particular its
constant does not depend on the hyperbolic metric.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Teichmuller.AngularTwist Fuchsian

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem translationLength_eq_metric_of_trace_sq
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (ht : 4 < (Matrix.trace A.val) ^ 2) :
    LiZhongQC.translationLength A = hTranslationLength (hSLIsometry A) := by
  have hh : LiZhongQC.IsHyperbolic A := by
    change 2 < |LiZhongQC.slTrace A|
    rw [LiZhongQC.slTrace, ← Matrix.trace_fin_two]
    nlinarith [sq_abs (Matrix.trace A.val), abs_nonneg (Matrix.trace A.val)]
  exact (LiZhongQC.translationLength_eq_inf_dist hh).1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The actual physical displacement of a signed angular axis matrix is
the absolute angular time. Its invariant axis is its entire given clock. -/
theorem axisTwistMatrix_axis_and_length
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v t : ℝ)
    (hv : v = 1 / 2 ∨ v = -(1 / 2)) (ht : t ≠ 0) :
    ∃ (hA : realSLMobius (axisTwistMatrix Q v t) ≠ 1)
      (htA : 4 < (Matrix.trace (axisTwistMatrix Q v t).val) ^ 2),
      range (stripClock Q) = (hHyperbolicAxis (axisTwistMatrix Q v t) hA htA).carrier ∧
      hTranslationLength (hSLIsometry (axisTwistMatrix Q v t)) = |t| := by
  have hvt : v * t ≠ 0 := by rcases hv with rfl | rfl <;> exact mul_ne_zero (by norm_num) ht
  have htr : Matrix.trace (axisTwistMatrix Q v t).val = 2 * Real.cosh (v * t) := by
    change Matrix.trace (Q * hLogDilationSL (v * t) * Q⁻¹).val = _
    have he := LiZhongQC.slTrace_conj Q (hLogDilationSL (v * t))
    simp only [LiZhongQC.slTrace, ← Matrix.trace_fin_two] at he
    rw [he, Matrix.trace_fin_two]
    change Real.exp (v * t) + Real.exp (-(v * t)) = 2 * Real.cosh (v * t)
    rw [Real.cosh_eq]
    ring
  have htA : 4 < (Matrix.trace (axisTwistMatrix Q v t).val) ^ 2 := by
    rw [htr]
    have hc := Real.one_lt_cosh.mpr hvt
    nlinarith
  have hA := realSLMobius_ne_one_of_trace_sq_gt_four (axisTwistMatrix Q v t) htA
  obtain ⟨hrange, hlength⟩ := equivariant_hGeodesic_axis_and_period
    (axisTwistMatrix Q v t) hA htA (stripClock_isHGeodesicParam Q) (2 * v * t)
    (fun u => axisTwistMatrix_clock Q v t u |>.symm)
  refine ⟨hA, htA, hrange, ?_⟩
  rw [← hlength]
  rcases hv with rfl | rfl <;> simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A single actual crossing gives a lower bound independent of its angle.
The word is the genuine signed axis translation followed by the old period. -/
theorem single_crossing_axisTwist_length_lower
    (Q B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : realSLMobius B ≠ 1) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (v t : ℝ) (hv : v = 1 / 2 ∨ v = -(1 / 2))
    (htW : 4 < (Matrix.trace (axisTwistMatrix Q v t * B).val) ^ 2)
    (p : ℍ) (hpQ : p ∈ range (stripClock Q))
    (hpB : p ∈ (hHyperbolicAxis B hB htB).carrier) :
    |t| ≤ LiZhongQC.translationLength B +
      LiZhongQC.translationLength (axisTwistMatrix Q v t * B) := by
  rw [translationLength_eq_metric_of_trace_sq B htB,
    translationLength_eq_metric_of_trace_sq (axisTwistMatrix Q v t * B) htW]
  by_cases ht : t = 0
  · have hnonneg := add_nonneg (hHyperbolic_translationLength_pos B hB htB).le
      (hHyperbolic_translationLength_pos (axisTwistMatrix Q v t * B)
        (realSLMobius_ne_one_of_trace_sq_gt_four _ htW) htW).le
    simpa only [ht, abs_zero] using hnonneg
  obtain ⟨hA, htA, haxis, hlength⟩ := axisTwistMatrix_axis_and_length Q v t hv ht
  have h := hTranslationLength_abs_sub_le_product_of_axes_meet
    (axisTwistMatrix Q v t) B hA hB htA htB htW p (haxis ▸ hpQ) hpB
  rw [hlength] at h
  linarith [le_abs_self (|t| - hTranslationLength (hSLIsometry B))]

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
open Hyperbolic Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- For one actual crossing, the original and genuinely deformed full-period
lengths together dominate the absolute physical angular time. -/
theorem actual_single_crossing_length_lower [ChartedSpace ℂ X]
    (d : NativeOnCutCrossingPeriodData p Γ Z b T 1)
    (hp : LiZhongQC.IsUniformization Γ p) (s : ℝ) (hs : 0 < s)
    (hf : ∀ z ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = Fuchsian.hLogDilationSL (k * s) • z)
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hZ : Z = p '' (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)
    (D' : Deck) (hequiv : ∀ z : ℍ, F (d.deck • z) = D' • F z)
    (hD : realSLMobius d.deck ≠ 1) (htD : 4 < (Matrix.trace d.deck.val) ^ 2)
    (htD' : 4 < (Matrix.trace D'.val) ^ 2) :
    |t| ≤ LiZhongQC.translationLength d.deck + LiZhongQC.translationLength D' := by
  let v := crossingSpeed d.clock (d.normalizerExtension 1) (d.cutExtension 1)
  let W := axisTwistMatrix (d.normalizerExtension 1) v t * d.deck
  have hword : crossingTwistProduct d.normalizerExtension
      (fun i => crossingSpeed d.clock (d.normalizerExtension i) (d.cutExtension i)) t 1 *
      d.deck = W := by
    simp only [crossingTwistProduct_succ, crossingTwistProduct_zero, one_mul,
      zero_add, W, v]
  obtain ⟨C, hC⟩ := d.actual_holonomy (by norm_num) hp s hs hf ho hZ t F hF D' hequiv
  rw [hword] at hC
  have hsq := congrArg Mobius.mobiusSquaredTrace hC
  rw [Mobius.mobiusSquaredTrace_conjugation, realSLMobius_squaredTrace,
    realSLMobius_squaredTrace] at hsq
  have heq : (Matrix.trace D'.val) ^ 2 = (Matrix.trace W.val) ^ 2 :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using hsq)
  have htW : 4 < (Matrix.trace W.val) ^ 2 := heq ▸ htD'
  have hlength := translationLength_eq_of_projective_conjugate D' W (realSLMobius C) hC
  obtain ⟨haxis, _hperiod⟩ := equivariant_hGeodesic_axis_and_period
    d.deck hD htD d.geodesic T d.equivariance
  rw [hlength]
  apply single_crossing_axisTwist_length_lower (d.normalizerExtension 1) d.deck
    hD htD v t (crossingSpeed_eq_half_or_neg_half _ _ _) htW (d.clock (d.cuts 1))
  · rw [d.normalizerExtension_le 1 (by norm_num)]
    exact d.crossing 1
  · exact haxis ▸ mem_range_self _

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
