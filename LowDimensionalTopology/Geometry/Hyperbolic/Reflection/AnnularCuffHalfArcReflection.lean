/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCuffHalfArcs

/-!
# The original reflection exchanges the actual closed cuff half-arcs

The original BV interval length identifies the genuine covering arclength
difference. Actual phase inversion then identifies reflected points on the
complementary original interval, so the same original map exchanges the two
actual closed half-arcs as sets. Their original clock, embedded images, two
endpoints, full cuff census and literal peripheral labels are retained.

The original six-foot geometry also supplies reflection clocks and BV phase
inversion for every given simple cuff covered by an original peripheral word,
without requiring an axis or perpendicular as an extra input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Actual phase inversion exchanges the two literal original BV half-arcs.
Their half-length hypothesis concerns the original rectifiable interval,
not a replacement arclength curve or a prescribed reversing clock. -/
theorem originalCuffReflection_image_half_period_intervals
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (J : X ≃ₜ X) (hJcuff : J '' range q.curve = range q.curve)
    (hJinv : Function.Involutive J)
    (hphase : ∀ a b : range q.curve,
      originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJcuff a)
        (originalCuffReflectionFoot q J hJcuff b) =
          (originalCuffTwistPhase q hq a b)⁻¹)
    (c₀ : range q.curve) (hfix₀ : J c₀.val = c₀.val)
    (s t : ℝ) (hst : s < t) (hts : t < s + 1) (hs : q.curve s = c₀.val)
    (hrect : R.toRiemannAtlas.IsChartwiseBVOn q.curve (Icc s t))
    (hlen : M.rectifiableCurveLength (RiemannSurfaceRectifiableCurvePiece.ofInterval
      q.curve q.continuous s t hst.le hrect) = ENNReal.ofReal (q.length.toReal / 2)) :
    J '' (q.curve '' Icc s t) = q.curve '' Icc t (s + 1) := by
  obtain ⟨γ, κ, hγ, hκcont, hκmono, hproj, hperiod⟩ := q.exists_actual_arclength_coordinate
  have hL := q.length_toReal_pos
  have hκhalf : κ t = κ s + q.length.toReal / 2 := by
    obtain ⟨hrect', hlen'⟩ := M.original_monotone_geodesic_interval_length hγ hκcont hκmono s t hst
    have he : (fun u => M.halfPlaneCover (γ (κ u))) = q.curve := funext hproj
    have heq : M.rectifiableCurveLength (RiemannSurfaceRectifiableCurvePiece.ofInterval
        q.curve q.continuous s t hst.le hrect) = ENNReal.ofReal (κ t - κ s) := by
      simpa only [he] using hlen'
    have hh := congrArg ENNReal.toReal (heq.symm.trans hlen)
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hκmono hst).le),
      ENNReal.toReal_ofReal (half_pos hL).le] at hh
    linarith
  have hfoot₀ : originalCuffReflectionFoot q J hJcuff c₀ = c₀ := Subtype.ext hfix₀
  have hpoint (u v : ℝ) (hcoord : κ v = 2 * κ s + q.length.toReal - κ u) :
      q.curve v = J (q.curve u) := by
    let a : range q.curve := ⟨q.curve u, mem_range_self u⟩
    let b : range q.curve := ⟨q.curve v, mem_range_self v⟩
    have hdis (w : ℝ) (c : range q.curve) (hc : q.curve w = c.val) :
        originalCuffSignedDisplacement q hq c₀ c =
          ((κ w - κ s : ℝ) : AddCircle q.length.toReal) := by
      unfold originalCuffSignedDisplacement
      rw [AddCircle.coe_sub,
        originalCuffLengthCoordinate_coe_of_arclength_parameter q hq
          hγ hκcont hκmono hproj hperiod c w hc,
        originalCuffLengthCoordinate_coe_of_arclength_parameter q hq
          hγ hκcont hκmono hproj hperiod c₀ s hs, ← AddCircle.coe_sub]
      congr 1
      ring
    have hneg : ((κ v - κ s : ℝ) : AddCircle q.length.toReal) =
        -((κ u - κ s : ℝ) : AddCircle q.length.toReal) := by
      have hv : κ v - κ s = q.length.toReal - (κ u - κ s) := by linarith
      rw [hv, AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
    have hb : originalCuffTwistPhase q hq c₀ b =
        (originalCuffTwistPhase q hq c₀ a)⁻¹ := by
      unfold originalCuffTwistPhase
      rw [hdis v b rfl, hdis u a rfl, hneg, AddCircle.toCircle_neg]
    have ha : originalCuffTwistPhase q hq c₀ (originalCuffReflectionFoot q J hJcuff a) =
        (originalCuffTwistPhase q hq c₀ a)⁻¹ := by
      simpa only [hfoot₀] using hphase c₀ a
    have hc := originalCuffTwistPhase_injective_right q hq c₀ (hb.trans ha.symm)
    exact congrArg Subtype.val hc
  have hselect (u a b : ℝ) (hab : a ≤ b)
      (htarget : 2 * κ s + q.length.toReal - κ u ∈ Icc (κ a) (κ b)) :
      ∃ v ∈ Icc a b, q.curve v = J (q.curve u) := by
    have himage : 2 * κ s + q.length.toReal - κ u ∈ κ '' Icc a b := by
      rw [hκcont.continuousOn.image_Icc_of_monotoneOn hab (hκmono.monotone.monotoneOn _)]
      exact htarget
    obtain ⟨v, hv, hcoord⟩ := himage
    exact ⟨v, hv, hpoint u v hcoord⟩
  apply subset_antisymm
  · rintro z ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hlow := hκmono.monotone hu.1
    have hhigh := hκmono.monotone hu.2
    obtain ⟨v, hv, hvalue⟩ := hselect u t (s + 1) hts.le (by
      rw [hκhalf, hperiod]
      constructor <;> linarith)
    exact ⟨v, hv, hvalue⟩
  · rintro z ⟨u, hu, rfl⟩
    have hlow := hκmono.monotone hu.1
    have hhigh := hκmono.monotone hu.2
    obtain ⟨v, hv, hvalue⟩ := hselect u s t hst.le (by
      rw [hκhalf]
      rw [hκhalf] at hlow
      rw [hperiod] at hhigh
      constructor <;> linarith)
    refine ⟨q.curve v, ⟨v, hv, rfl⟩, ?_⟩
    rw [hvalue, hJinv]

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "R" => threeBoundaryQuotientRiemannSurface D
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout
local notation "A" => annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr

/-- Every actual simple original cuff covered by the specified raw peripheral
word has its true reversing reflection clock and BV phase inversion. No axis,
perpendicular, or reversing-clock input remains. -/
theorem annularOriginalCuff_reflection_clock_and_phase_of_covers
    (i : Fin 3) (q : OriginalClosedGeodesic M)
    (hcov : LiZhongQC.Covers (M).halfPlaneCover (A i) q.toLoop)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain)) :
    (∃ θ : ℝ → ℝ, Continuous θ ∧ StrictAnti θ ∧
      (∀ t : ℝ, θ (t + 1) = θ t - 1) ∧
      ∀ t : ℝ, q.curve (θ t) = J (q.curve t)) ∧
    ∃ hJcuff : J '' range q.curve = range q.curve,
      ∀ c₀ c₁ : range q.curve,
        originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJcuff c₀)
          (originalCuffReflectionFoot q J hJcuff c₁) =
            (originalCuffTwistPhase q hq c₀ c₁)⁻¹ := by
  obtain ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13, h12, h21, h23, h32, h31, h13⟩ :=
    annularPairReflectionMirrors_exists_sixFeet E r x hE hr hin hout
  fin_cases i
  · have hN : (A 0 • · : ℍ → ℍ) '' K12.carrier = K12.carrier := by
      change (reflectionProductSL (S 0) (S 1) • · : ℍ → ℍ) '' K12.carrier = K12.carrier
      exact reflectionProductSL_preserves_perpendicular (S 0) (S 1) K12 p12 p21 h12 h21
    exact annularOriginalCuff_reflection_clock_and_phase E r x hE hr hin hout
      0 q hcov hq K12 hN 0 p12 h12
  · have hN : (A 1 • · : ℍ → ℍ) '' K31.carrier = K31.carrier := by
      change (reflectionProductSL (S 2) (S 0) • · : ℍ → ℍ) '' K31.carrier = K31.carrier
      exact reflectionProductSL_preserves_perpendicular (S 2) (S 0) K31 p31 p13 h31 h13
    exact annularOriginalCuff_reflection_clock_and_phase E r x hE hr hin hout
      1 q hcov hq K31 hN 0 p13 h13
  · have hN : (A 2 • · : ℍ → ℍ) '' K23.carrier = K23.carrier := by
      change (reflectionProductSL (S 1) (S 2) • · : ℍ → ℍ) '' K23.carrier = K23.carrier
      exact reflectionProductSL_preserves_perpendicular (S 1) (S 2) K23 p23 p32 h23 h32
    exact annularOriginalCuff_reflection_clock_and_phase E r x hE hr hin hout
      2 q hcov hq K23 hN 1 p23 h23

/-- The same original annular reflection exchanges the two closed embedded
BV half-arcs of each actual cuff, with the original full-word labels and
complete boundary-component census. -/
theorem annularPair_original_cuff_reflection_exchanges_half_arcs :
    ∃ q : Fin 3 → OriginalClosedGeodesic M,
      ∃ hq : ∀ i, Function.Injective ((q i).periodic.lift :
        AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain),
      (∀ i, LiZhongQC.Covers (M).halfPlaneCover (A i) (q i).toLoop) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ z ∈ frontier (threeBoundaryOpenCore D
          (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin)),
          connectedComponentIn (frontier (threeBoundaryOpenCore D
            (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin))) z = T} ∧
      ∃ c₀ c₁ : (i : Fin 3) → range (q i).curve,
        ∀ i, (∀ c : range (q i).curve, J c.val = c.val ↔ c = c₀ i ∨ c = c₁ i) ∧
          originalCuffTwistPhase (q i) (hq i) (c₀ i) (c₁ i) = -1 ∧
          ∃ s t : ℝ, ∃ hst : s < t, ∃ hts : t < s + 1,
            (q i).curve s = (c₀ i).val ∧ (q i).curve t = (c₁ i).val ∧
            (q i).curve (s + 1) = (c₀ i).val ∧
            InjOn (q i).curve (Icc s t) ∧ InjOn (q i).curve (Icc t (s + 1)) ∧
            (q i).curve '' Icc s t ∪ (q i).curve '' Icc t (s + 1) = range (q i).curve ∧
            (q i).curve '' Icc s t ∩ (q i).curve '' Icc t (s + 1) = {(c₀ i).val, (c₁ i).val} ∧
            J '' ((q i).curve '' Icc s t) = (q i).curve '' Icc t (s + 1) ∧
            ∃ hrect₀ : (R).toRiemannAtlas.IsChartwiseBVOn (q i).curve (Icc s t),
            ∃ hrect₁ : (R).toRiemannAtlas.IsChartwiseBVOn (q i).curve (Icc t (s + 1)),
              (M).rectifiableCurveLength (RiemannSurfaceRectifiableCurvePiece.ofInterval
                (q i).curve (q i).continuous s t hst.le hrect₀) =
                  ENNReal.ofReal ((q i).length.toReal / 2) ∧
              (M).rectifiableCurveLength (RiemannSurfaceRectifiableCurvePiece.ofInterval
                (q i).curve (q i).continuous t (s + 1) hts.le hrect₁) =
                  ENNReal.ofReal ((q i).length.toReal / 2) := by
  obtain ⟨q, hq, hcov, hinj, hall, c₀, c₁, harcs⟩ :=
    annularPair_original_cuff_two_half_arcs E r x hE hr hin hout
  refine ⟨q, hq, hcov, hinj, hall, c₀, c₁, ?_⟩
  intro i
  obtain ⟨hfixed, hminus, s, t, hst, hts, hs, ht, hsperiod, hinj₀, hinj₁, hunion, hinter,
      hrect₀, hrect₁, hlen₀, hlen₁⟩ := harcs i
  obtain ⟨_hclock, hJcuff, hphase⟩ :=
    annularOriginalCuff_reflection_clock_and_phase_of_covers E r x hE hr hin hout i (q i) (hcov i) (hq i)
  have he := originalCuffReflection_image_half_period_intervals (q i) (hq i) J hJcuff
    (annularPairDiscQuotientReflection_involutive E r x hE hr hin hout) hphase
    (c₀ i) ((hfixed (c₀ i)).mpr (Or.inl rfl)) s t hst hts hs hrect₀ hlen₀
  exact ⟨hfixed, hminus, s, t, hst, hts, hs, ht, hsperiod, hinj₀, hinj₁, hunion, hinter,
    he, hrect₀, hrect₁, hlen₀, hlen₁⟩

end LowDimensionalTopology.Geometry.Hyperbolic
