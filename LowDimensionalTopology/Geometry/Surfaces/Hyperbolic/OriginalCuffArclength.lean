/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffTwistPhase

/-!
# Actual BV prefixes in a cuff's covering arclength coordinate

The original periodic curve may have a singular parametrization. Its full BV
prefix lengths are computed through the genuine monotone coordinate on an
actual unit-speed covering axis. The coordinate is constructed from the
original geodesic, with its actual full period and covering projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped unitInterval UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic

variable {Y : Type} [TopologicalSpace Y] {R : RiemannSurface Y}
variable {B : HyperbolicSurfaceModel R}

/-- Every actual prefix has its literal BV length in any actual increasing
unit-speed covering coordinate. The zero prefix is included. -/
theorem originalCuffPrefixPiece_length_of_arclength_coordinate
    (q : OriginalClosedGeodesic B) {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t : ℝ, B.halfPlaneCover (γ (κ t)) = q.curve t) (r : I) :
    B.rectifiableCurveLength (originalCuffPrefixPiece q r) =
      ENNReal.ofReal (κ r - κ 0) := by
  obtain ⟨d, hda, hdb, hdpoint, hdlen⟩ :=
    hγ.exists_c1_affine_piece (κ 0) (κ r) (hκmono.monotone r.property.1)
  by_cases hr : (r : ℝ) = 0
  · calc
      B.rectifiableCurveLength (originalCuffPrefixPiece q r) =
          d.toRectifiableCurve.weightedLength (fun ζ : ℂ => ENNReal.ofReal (1 / ζ.im)) := by
        apply B.rectifiableCurveLength_eq_of_lift _ d.toRectifiableCurve hda hdb
          (fun t _ => (d.curve t).im_pos)
        intro t
        change B.halfPlaneCover (d.curve t) = q.curve (0 + ((r : ℝ) - 0) * (t : ℝ))
        rw [hdpoint, hr]
        simpa only [sub_self, zero_mul, add_zero, sub_zero] using hproj 0
      _ = ENNReal.ofReal d.length := d.toRectifiableCurve_weightedLength hda hdb
      _ = ENNReal.ofReal (κ r - κ 0) := congrArg ENNReal.ofReal hdlen
  · have hrpos : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    let L : ℝ := κ r - κ 0
    have hL : 0 < L := sub_pos.mpr (hκmono hrpos)
    let e : C(I, ℍ) :=
      ⟨fun t => γ (κ ((r : ℝ) * (t : ℝ))),
        hγ.1.continuous.comp (hκcont.comp (continuous_const.mul continuous_subtype_val))⟩
    obtain ⟨c, hca, hcb, hcpoint, hclen⟩ :=
      B.exists_rectifiableCurve_of_continuous_lift (originalCuffPrefixPiece q r) e
        (fun t => by
          change B.halfPlaneCover (γ (κ ((r : ℝ) * (t : ℝ)))) =
            q.curve (0 + ((r : ℝ) - 0) * (t : ℝ))
          simpa only [zero_add, sub_zero] using (hproj ((r : ℝ) * (t : ℝ))))
    let reparam : ℝ → ℝ := fun t => (κ ((r : ℝ) * t) - κ 0) / L
    have hσcont : Continuous reparam :=
      ((hκcont.comp (continuous_const.mul continuous_id)).sub continuous_const).div_const L
    have hσmono : Monotone reparam := by
      intro s t hst
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (hκmono.monotone
          (mul_le_mul_of_nonneg_left hst r.property.1)) _) hL.le
    have hσ0 : reparam 0 = 0 := by simp only [reparam, mul_zero, sub_self, zero_div]
    have hσ1 : reparam 1 = 1 := by
      dsimp only [reparam]
      rw [mul_one]
      exact div_self hL.ne'
    have hσimage : reparam '' Icc 0 1 = Icc 0 1 := by
      simpa only [hσ0, hσ1] using hσcont.continuousOn.image_Icc_of_monotoneOn
        zero_le_one (hσmono.monotoneOn (Icc (0 : ℝ) 1))
    let ρ : ℂ → ℝ≥0∞ := fun ζ => ENNReal.ofReal (1 / ζ.im)
    have htransport : c.weightedLength ρ = d.toRectifiableCurve.weightedLength ρ := by
      apply RectifiableCurve.weightedLength_eq_of_monotone_onto_reparam
        c d.toRectifiableCurve reparam
      · simpa only [hca, hcb] using hσmono.monotoneOn (s := Icc (0 : ℝ) 1)
      · simpa only [hca, hcb, C1CurvePiece.toRectifiableCurve_a,
          C1CurvePiece.toRectifiableCurve_b, hda, hdb] using hσimage
      · simpa only [hca, C1CurvePiece.toRectifiableCurve_a, hda] using hσ0
      · simpa only [hcb, C1CurvePiece.toRectifiableCurve_b, hdb] using hσ1
      · intro t ht
        have htI : t ∈ Icc (0 : ℝ) 1 := by simpa only [hca, hcb] using ht
        rw [hcpoint ⟨t, htI⟩]
        change (γ (κ ((r : ℝ) * t)) : ℂ) = (d.curve (reparam t) : ℂ)
        apply congrArg ((↑) : ℍ → ℂ)
        rw [hdpoint]
        apply congrArg γ
        change κ ((r : ℝ) * t) = κ 0 + L * ((κ ((r : ℝ) * t) - κ 0) / L)
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hL.ne']
        ring
    calc
      B.rectifiableCurveLength (originalCuffPrefixPiece q r) = c.weightedLength ρ := hclen.symm
      _ = d.toRectifiableCurve.weightedLength ρ := htransport
      _ = ENNReal.ofReal d.length := d.toRectifiableCurve_weightedLength hda hdb
      _ = ENNReal.ofReal (κ r - κ 0) := congrArg ENNReal.ofReal hdlen

/-- Every original cuff has one actual covering arclength coordinate computing
all its literal BV prefixes, with its full original length as period. -/
theorem OriginalClosedGeodesic.exists_actual_prefix_arclength_coordinate
    (q : OriginalClosedGeodesic B) :
    ∃ (γ : ℝ → ℍ) (κ : ℝ → ℝ),
      IsHGeodesicParam γ ∧ Continuous κ ∧ StrictMono κ ∧
      (∀ t : ℝ, B.halfPlaneCover (γ (κ t)) = q.curve t) ∧
      (∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal) ∧
      ∀ r : I, B.rectifiableCurveLength (originalCuffPrefixPiece q r) =
        ENNReal.ofReal (κ r - κ 0) := by
  obtain ⟨γ, κ, hγ, hκcont, hκmono, hproj, hperiod⟩ :=
    q.exists_actual_arclength_coordinate
  exact ⟨γ, κ, hγ, hκcont, hκmono, hproj, hperiod,
    originalCuffPrefixPiece_length_of_arclength_coordinate q hγ hκcont hκmono hproj⟩

/-- The prefix at the full parameter endpoint is the same original full
period used by the cuff phase. -/
theorem originalCuffPrefixPiece_one_length (q : OriginalClosedGeodesic B) :
    B.rectifiableCurveLength (originalCuffPrefixPiece q 1) = q.length := by
  apply B.rectifiableCurveLength_congr (originalCuffPrefixPiece q 1) q.toRectifiable
  intro t
  change q.curve (0 + ((1 : ℝ) - 0) * (t : ℝ)) = q.curve (t : ℝ)
  simp only [sub_zero, one_mul, zero_add]

/-- The specified actual foot has precisely its covering arclength coordinate,
with the origin at the given original parameter zero. -/
theorem originalCuffLengthCoordinate_of_arclength_coordinate
    (q : OriginalClosedGeodesic B)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t : ℝ, B.halfPlaneCover (γ (κ t)) = q.curve t)
    (c : range q.curve) :
    originalCuffLengthCoordinate q hq c = κ (originalCuffPointTime q hq c) - κ 0 := by
  let u := originalCuffPointTime q hq c
  change (B.rectifiableCurveLength
    (originalCuffPrefixPiece q ⟨u, u.property.1, u.property.2.le⟩)).toReal = _
  rw [originalCuffPrefixPiece_length_of_arclength_coordinate q hγ hκcont hκmono hproj]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hκmono.monotone u.property.1))

/-- The same full BV signed displacement is the difference of the two actual
covering coordinates modulo the full original cuff length. -/
theorem originalCuffSignedDisplacement_of_arclength_coordinate
    (q : OriginalClosedGeodesic B)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t : ℝ, B.halfPlaneCover (γ (κ t)) = q.curve t)
    (c₀ c₁ : range q.curve) :
    originalCuffSignedDisplacement q hq c₀ c₁ =
      ((κ (originalCuffPointTime q hq c₁) - κ (originalCuffPointTime q hq c₀) : ℝ) :
        AddCircle q.length.toReal) := by
  unfold originalCuffSignedDisplacement
  rw [originalCuffLengthCoordinate_of_arclength_coordinate q hq hγ hκcont hκmono hproj,
    originalCuffLengthCoordinate_of_arclength_coordinate q hq hγ hκcont hκmono hproj]
  congr 1
  ring

end LowDimensionalTopology.Geometry.Surfaces
