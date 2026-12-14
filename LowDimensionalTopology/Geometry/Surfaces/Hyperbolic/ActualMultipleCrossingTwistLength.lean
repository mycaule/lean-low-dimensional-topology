/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AngularNativeAdjacentPeriods
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularAdjacentIsometries
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CanonicalBandTwistDistanceLowerBound
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ActualSignedTwoCrossingTwistLength

/-! A uniform signed lower bound for an arbitrary actual crossing period.
Two adjacent source cuff lifts bracket the true deformed axis inside two
full target periods, and actual canonical collar fibres control their widths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
open Hyperbolic Fuchsian Mobius Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

private theorem normalized_clock_line (A : Deck) :
    (A⁻¹ • · : ℍ → ℍ) ''
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A)).carrier =
        (HalfPlaneLine.vertical 0).carrier := by
  rw [← translated_imaginaryAxisParam_range, ← range_comp]
  change range (fun r : ℝ => A⁻¹ • (A • imaginaryAxisParam r)) = _
  simp only [inv_smul_smul, imaginaryAxisParam_range]

/-- Arbitrarily many genuine crossings admit the same metric-independent
signed lower estimate. Both signs and time zero are covered. -/
theorem actual_multiple_crossing_abs_length_lower [ChartedSpace ℂ X]
    (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 2 ≤ n)
    (hp : LiZhongQC.IsUniformization Γ p) (s : ℝ) (hs : 0 < s)
    (hf : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = hLogDilationSL (k * s) • z)
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hZ : Z = p '' (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)
    (E : Deck) (hequiv : ∀ z : ℍ, F (d.deck • z) = E • F z)
    (hD : realSLMobius d.deck ≠ 1) (htD : 4 < (Matrix.trace d.deck.val) ^ 2)
    (htE : 4 < (Matrix.trace E.val) ^ 2) :
    |t| ≤ 2 * (2 * s) + 2 * LiZhongQC.translationLength d.deck + 2 * LiZhongQC.translationLength E := by
  let A := d.normalizer 0
  let B := d.previousFrame
  let C := d.nextFrame
  let x := d.previousTime
  let y := d.nextTime
  have hb := d.neighbor_bounds hn
  have hd := d.neighbor_disjoint hn
  have hne := d.neighbor_clock_ne hn
  have hdeck (u v : ℍ) (huv : p u = p v) :
      ∃ K : Deck, (∀ w : ℍ, p (K • w) = p w) ∧ K • u = v := by
    obtain ⟨K, hK, he⟩ := (hp.2.2.2 u v).mp huv
    exact ⟨K, LiZhongQC.s30a_p_smul hp hK, he⟩
  have hAg : ∀ w : ℍ, p (A • w) = p w := LiZhongQC.s30a_p_smul hp (d.normalizer_mem 0)
  have hBg : ∀ w : ℍ, p (B • w) = p w := LiZhongQC.s30a_p_smul hp d.previousFrame_mem
  have hCg : ∀ w : ℍ, p (C • w) = p w := LiZhongQC.s30a_p_smul hp (d.nextFrame_mem hn)
  obtain ⟨P, hPB, hPA⟩ := hF.adjacent_clocks p s hp.1.isLocalHomeomorph hf hs t F ho hdeck
    d.geodesic hb.1.2 B A hBg hAg d.previous_crossing d.central_crossing hne.2.1 hne.1 (by
      intro r hr
      rw [← hZ]
      exact d.previous_gap hn hp r hr)
  obtain ⟨Q, hQA, hQC⟩ := hF.adjacent_clocks p s hp.1.isLocalHomeomorph hf hs t F ho hdeck
    d.geodesic hb.2.1 A C hAg hCg d.central_crossing (d.next_crossing hn) hne.1 hne.2.2 (by
      intro r hr
      rw [← hZ]
      exact d.next_gap hn r hr)
  have hE := realSLMobius_ne_one_of_trace_sq_gt_four E htE
  have haxisPeriod := equivariant_hGeodesic_axis_and_period d.deck hD htD d.geodesic T d.equivariance
  have hpoints := exists_adjacent_axis_points_with_period_bounds d.deck E hD htD hE htE F hequiv
    d.clock d.geodesic haxisPeriod.1 T d.period_pos d.equivariance A B C hb.1 hb.2
    d.central_crossing d.previous_crossing (d.next_crossing hn) hne.1 hne.2.1 hne.2.2
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  let v := crossingSpeed d.clock A 0
  obtain ⟨b₀, c₀, b₁, c₁, hb₀, hc₀, hb₁, hc₁, hold, hnew⟩ :=
    normalize_adjacent_axis_points F A B C P Q v t
      (-(crossingSpeed d.clock B x * t)) (crossingSpeed d.clock C y * t)
      (2 * T) (2 * hTranslationLength (hSLIsometry E))
      (by intro u; simpa only [sub_eq_add_neg] using hPB u) hPA hQA hQC hpoints
  let LA := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A)
  let LB := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)
  let LC := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ C)
  have hcentral := d.neighbor_central_hDisjoint hn
  have hBnorm : (HalfPlaneLine.vertical 0).HDisjoint
      (LB.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)) :=
    LA.hDisjoint_normalized_vertical LB A (normalized_clock_line A) hcentral.1
  have hCnorm : (HalfPlaneLine.vertical 0).HDisjoint
      (LC.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)) :=
    LA.hDisjoint_normalized_vertical LC A (normalized_clock_line A) hcentral.2
  have havoidB : Disjoint (LB.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)).carrier
      (hCanonicalRegion (hLogDilationSL s)) := by
    rw [HalfPlaneLine.realGLMap_carrier, ← translated_imaginaryAxisParam_range]
    exact normalized_cuff_line_avoids_canonicalRegion hp s hf A B (d.normalizer_mem 0)
      ((d.previous_trace hp).trans hZ) hd.2.1
  have havoidC : Disjoint (LC.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)).carrier
      (hCanonicalRegion (hLogDilationSL s)) := by
    rw [HalfPlaneLine.realGLMap_carrier, ← translated_imaginaryAxisParam_range]
    exact normalized_cuff_line_avoids_canonicalRegion hp s hf A C (d.normalizer_mem 0)
      ((d.next_trace hn).trans hZ) hd.2.2.1
  have hbound := signed_axis_twist_distance_lower_bound_of_canonicalBand_avoidance A LB LC
    hBnorm hCnorm s hs havoidB havoidC b₀ b₁ c₀ c₁
    ((translated_imaginaryAxisParam_range B).subset hb₀)
    ((translated_imaginaryAxisParam_range B).subset hb₁)
    ((translated_imaginaryAxisParam_range C).subset hc₀)
    ((translated_imaginaryAxisParam_range C).subset hc₁)
    v t (crossingSpeed_eq_half_or_neg_half _ _ _)
  change |t| ≤ 2 * (2 * s) + dist b₀ c₀ + dist b₁ (axisTwistMatrix A v t • c₁) at hbound
  have hfinal : |t| ≤ 2 * (2 * s) + 2 * T + 2 * hTranslationLength (hSLIsometry E) := by
    linarith
  have hDhyp := qc_isHyperbolic_of_hTranslationLength_pos d.deck
    (hHyperbolic_translationLength_pos d.deck hD htD)
  have hEhyp := qc_isHyperbolic_of_hTranslationLength_pos E
    (hHyperbolic_translationLength_pos E hE htE)
  have hTlen : T = LiZhongQC.translationLength d.deck := by
    rw [liZhong_translationLength_eq_native d.deck hDhyp]
    simpa only [abs_of_pos d.period_pos] using haxisPeriod.2
  rwa [hTlen, ← liZhong_translationLength_eq_native E hEhyp] at hfinal

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
