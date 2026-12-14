/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCuffReflectionFixedPoints

/-!
# The two genuine BV half-arcs of the original reflected cuffs

The half-period signed displacement determines an actual parameter `t` between
`s` and `s+1`. The two closed original subarcs are embedded, cover the entire
cuff, intersect exactly at the two seam feet, and have literal original BV
length equal to half of the complete original length. Singular increasing
clocks and arbitrary starting feet are retained throughout.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A simple original period is injective on every closed subinterval shorter
than one whole parameter period; no speed assumption is used. -/
theorem OriginalClosedGeodesic.injOn_short_period_interval
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (s t : ℝ) (hst : t < s + 1) : InjOn q.curve (Icc s t) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro a ha b hb he
  have hc : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) := by
    apply hq
    simpa only [q.periodic.lift_coe] using he
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
    ⟨ha.1, ha.2.trans_lt hst⟩ ⟨hb.1, hb.2.trans_lt hst⟩).mp hc

/-- A half-period BV displacement gives two genuine embedded half-cuff arcs
in the original clock. Both literal BV interval lengths are half the complete
original length, even when the clock is singular or the first foot is not at zero. -/
theorem originalCuff_half_period_intervals
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (c₀ c₁ : range q.curve)
    (hhalf : originalCuffSignedDisplacement q hq c₀ c₁ =
      ((q.length.toReal / 2 : ℝ) : AddCircle q.length.toReal)) :
    ∃ s t : ℝ, ∃ hst : s < t, ∃ hts : t < s + 1,
      q.curve s = c₀.val ∧ q.curve t = c₁.val ∧ q.curve (s + 1) = c₀.val ∧
      InjOn q.curve (Icc s t) ∧ InjOn q.curve (Icc t (s + 1)) ∧
      q.curve '' Icc s t ∪ q.curve '' Icc t (s + 1) = range q.curve ∧
      q.curve '' Icc s t ∩ q.curve '' Icc t (s + 1) = {c₀.val, c₁.val} ∧
      ∃ hrect₀ : R.toRiemannAtlas.IsChartwiseBVOn q.curve (Icc s t),
      ∃ hrect₁ : R.toRiemannAtlas.IsChartwiseBVOn q.curve (Icc t (s + 1)),
        M.rectifiableCurveLength (RiemannSurfaceRectifiableCurvePiece.ofInterval
          q.curve q.continuous s t hst.le hrect₀) = ENNReal.ofReal (q.length.toReal / 2) ∧
        M.rectifiableCurveLength (RiemannSurfaceRectifiableCurvePiece.ofInterval
          q.curve q.continuous t (s + 1) hts.le hrect₁) = ENNReal.ofReal (q.length.toReal / 2) := by
  obtain ⟨γ, κ, hγ, hκcont, hκmono, hproj, hperiod⟩ := q.exists_actual_arclength_coordinate
  let s : ℝ := originalCuffPointTime q hq c₀
  have hL : 0 < q.length.toReal := q.length_toReal_pos
  have htarget : κ s + q.length.toReal / 2 ∈ κ '' Icc s (s + 1) := by
    rw [hκcont.continuousOn.image_Icc_of_monotoneOn (by linarith : s ≤ s + 1)
      (hκmono.monotone.monotoneOn _), hperiod]
    constructor <;> linarith
  obtain ⟨t, _ht, hcoord⟩ := htarget
  have hst : s < t := hκmono.lt_iff_lt.mp (by rw [hcoord]; linarith)
  have hts : t < s + 1 := hκmono.lt_iff_lt.mp (by rw [hcoord, hperiod]; linarith)
  have hs : q.curve s = c₀.val := originalCuffPointTime_spec q hq c₀
  let d : range q.curve := ⟨q.curve t, mem_range_self t⟩
  have hds : originalCuffSignedDisplacement q hq c₀ d =
      ((q.length.toReal / 2 : ℝ) : AddCircle q.length.toReal) := by
    unfold originalCuffSignedDisplacement
    rw [AddCircle.coe_sub,
      originalCuffLengthCoordinate_coe_of_arclength_parameter q hq hγ hκcont hκmono hproj hperiod d t rfl,
      originalCuffLengthCoordinate_coe_of_arclength_parameter q hq hγ hκcont hκmono hproj hperiod c₀ s hs,
      ← AddCircle.coe_sub]
    congr 1
    linarith
  have hd : d = c₁ := originalCuffTwistPhase_injective_right q hq c₀
    (congrArg AddCircle.toCircle (hds.trans hhalf.symm))
  have ht : q.curve t = c₁.val := congrArg Subtype.val hd
  have hsperiod : q.curve (s + 1) = c₀.val := (q.periodic s).trans hs
  have hinter : q.curve '' Icc s t ∩ q.curve '' Icc t (s + 1) = {c₀.val, c₁.val} := by
    ext z
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, v, hv, he⟩
      simp only [mem_insert_iff, mem_singleton_iff]
      by_cases hus : u = s
      · exact Or.inl (hus ▸ hs)
      by_cases hvs : v = s + 1
      · exact Or.inl (he.symm.trans (hvs ▸ hsperiod))
      have hc : (u : AddCircle (1 : ℝ)) = (v : AddCircle (1 : ℝ)) := by
        apply hq
        simpa only [q.periodic.lift_coe] using he.symm
      let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      have huv : u = v := (AddCircle.coe_eq_coe_iff_of_mem_Ico
        (show u ∈ Ico s (s + 1) from ⟨hu.1, hu.2.trans_lt hts⟩)
        (show v ∈ Ico s (s + 1) from ⟨hst.le.trans hv.1, lt_of_le_of_ne hv.2 hvs⟩)).mp hc
      have hut : u = t := by linarith [hu.2, hv.1]
      exact Or.inr (hut ▸ ht)
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨⟨s, ⟨le_rfl, hst.le⟩, hs⟩, ⟨s + 1, ⟨hts.le, le_rfl⟩, hsperiod⟩⟩
      · exact ⟨⟨t, ⟨hst.le, le_rfl⟩, ht⟩, ⟨t, ⟨le_rfl, hts.le⟩, ht⟩⟩
  have interval_length (a b : ℝ) (hab : a < b) :
      ∃ hrect : R.toRiemannAtlas.IsChartwiseBVOn q.curve (Icc a b),
        M.rectifiableCurveLength (RiemannSurfaceRectifiableCurvePiece.ofInterval
          q.curve q.continuous a b hab.le hrect) = ENNReal.ofReal (κ b - κ a) := by
    obtain ⟨hrect, hlength⟩ := M.original_monotone_geodesic_interval_length hγ hκcont hκmono a b hab
    have he : (fun u => M.halfPlaneCover (γ (κ u))) = q.curve := funext hproj
    have hrectq : R.toRiemannAtlas.IsChartwiseBVOn q.curve (Icc a b) := by
      simpa only [he] using hrect
    refine ⟨hrectq, ?_⟩
    simpa only [he] using hlength
  obtain ⟨hrect₀, hlen₀⟩ := interval_length s t hst
  obtain ⟨hrect₁, hlen₁⟩ := interval_length t (s + 1) hts
  refine ⟨s, t, hst, hts, hs, congrArg Subtype.val hd, (q.periodic s).trans hs,
    q.injOn_short_period_interval hq s t hts,
    q.injOn_short_period_interval hq t (s + 1) (by linarith), ?_, hinter, hrect₀, hrect₁, ?_, ?_⟩
  · rw [← image_union, Icc_union_Icc_eq_Icc hst.le hts.le]
    exact q.periodic.image_Icc zero_lt_one s
  · rw [hlen₀]
    congr 1
    linarith
  · rw [hlen₁, hperiod]
    congr 1
    linarith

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

/-- On all three original cuffs the exact two reflection-fixed seam feet
split the same original full-period curve into two embedded BV arcs of equal
half length. The entire original boundary-component census is retained. -/
theorem annularPair_original_cuff_two_half_arcs :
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
            ∃ hrect₀ : (R).toRiemannAtlas.IsChartwiseBVOn (q i).curve (Icc s t),
            ∃ hrect₁ : (R).toRiemannAtlas.IsChartwiseBVOn (q i).curve (Icc t (s + 1)),
              (M).rectifiableCurveLength (RiemannSurfaceRectifiableCurvePiece.ofInterval
                (q i).curve (q i).continuous s t hst.le hrect₀) =
                  ENNReal.ofReal ((q i).length.toReal / 2) ∧
              (M).rectifiableCurveLength (RiemannSurfaceRectifiableCurvePiece.ofInterval
                (q i).curve (q i).continuous t (s + 1) hts.le hrect₁) =
                  ENNReal.ofReal ((q i).length.toReal / 2) := by
  obtain ⟨q, hq, hcov, hinj, hall, c₀, c₁, hfeet⟩ :=
    annularPair_original_cuff_exact_fixed_points E r x hE hr hin hout
  refine ⟨q, hq, hcov, hinj, hall, c₀, c₁, ?_⟩
  intro i
  obtain ⟨_hne, hd, hphase, hfixed, _hcircle⟩ := hfeet i
  exact ⟨hfixed, hphase, originalCuff_half_period_intervals (q i) (hq i) (c₀ i) (c₁ i) hd⟩

end LowDimensionalTopology.Geometry.Hyperbolic
