module

public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.SideNormalGeometry
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.Klein.Closed
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.SpecialFunctions.Arcosh

public section

open Set AffineMap
open scoped UpperHalfPlane Complex.UnitDisc

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

open LowDimensionalTopology.Geometry.Hyperbolic

@[expose] noncomputable def kleinChordCrossRatio (a x y b : ℂ) : ℝ :=
  (dist y a * dist b x) / (dist x a * dist b y)

private theorem chord_inner_gap {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (s t : ℝ) :
    1 - inner ℝ (lineMap a b s) (lineMap a b t) =
      ((1 - s) * t + s * (1 - t)) * (1 - inner ℝ a b) := by
  simp only [lineMap_apply_module, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, ha, hb, real_inner_comm a b]
  ring

private theorem chord_cosh {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z w : ℍ) (s t : ℝ)
    (hz : halfPlaneKleinCoordinate z = lineMap a b s)
    (hw : halfPlaneKleinCoordinate w = lineMap a b t) :
    Real.cosh (dist z w) = halfPlaneKleinHeight z * halfPlaneKleinHeight w *
      ((1 - s) * t + s * (1 - t)) * (1 - inner ℝ a b) := by
  calc
    Real.cosh (dist z w) = halfPlaneKleinHeight z * halfPlaneKleinHeight w -
        inner ℝ (halfPlanePointSpatial z) (halfPlanePointSpatial w) :=
      (halfPlanePoint_cosh_distance z w).symm
    _ = halfPlaneKleinHeight z * halfPlaneKleinHeight w *
        (1 - inner ℝ (halfPlaneKleinCoordinate z) (halfPlaneKleinCoordinate w)) := by
      simp only [halfPlanePointSpatial, real_inner_smul_left, real_inner_smul_right]
      ring
    _ = _ := by
      rw [hz, hw, chord_inner_gap ha hb]
      ring

private theorem dist_chord_parameters {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (z w : ℍ) {t u : ℝ} (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (hz : halfPlaneKleinCoordinate z = lineMap a b t)
    (hw : halfPlaneKleinCoordinate w = lineMap a b u) :
    dist z w = |Real.log (u * (1 - t) / (t * (1 - u)))| / 2 := by
  let c := 1 - inner ℝ a b
  let A := halfPlaneKleinHeight z * halfPlaneKleinHeight w * c
  let N := u * (1 - t)
  let D := t * (1 - u)
  have hN : 0 < N := mul_pos hu.1 (sub_pos.mpr ht.2)
  have hD : 0 < D := mul_pos ht.1 (sub_pos.mpr hu.2)
  have unit (p : ℍ) (s : ℝ) (hp : halfPlaneKleinCoordinate p = lineMap a b s) :
      2 * halfPlaneKleinHeight p ^ 2 * s * (1 - s) * c = 1 := by
    have h := chord_cosh ha hb p p s s hp hp
    rw [dist_self, Real.cosh_zero] at h
    change 1 = halfPlaneKleinHeight p * halfPlaneKleinHeight p *
      ((1 - s) * s + s * (1 - s)) * c at h
    linear_combination -h
  have hA : A ^ 2 = 1 / (4 * N * D) := by
    apply (eq_div_iff (by positivity : 4 * N * D ≠ 0)).mpr
    calc
      A ^ 2 * (4 * N * D) = (2 * halfPlaneKleinHeight z ^ 2 * t * (1 - t) * c) *
          (2 * halfPlaneKleinHeight w ^ 2 * u * (1 - u) * c) := by
        dsimp [A, N, D]
        ring
      _ = 1 := by rw [unit z t hz, unit w u hw, one_mul]
  have hc : Real.cosh (dist z w) = A * (N + D) := by
    rw [chord_cosh ha hb z w t u hz hw]
    dsimp [A, N, D, c]
    ring
  have hs : Real.cosh (dist z w) ^ 2 = (N + D) ^ 2 / (4 * N * D) := by
    rw [hc, mul_pow, hA]
    ring
  have he : Real.cosh (2 * dist z w) = Real.cosh |Real.log (N / D)| := by
    simp only [Real.cosh_two_mul, Real.sinh_sq, hs, Real.cosh_abs,
      Real.cosh_log (div_pos hN hD), inv_div]
    field_simp [hN.ne', hD.ne']; ring
  have hdouble := Real.cosh_injOn (show 0 ≤ 2 * dist z w by positivity) (abs_nonneg _) he
  change dist z w = |Real.log (N / D)| / 2
  linarith only [hdouble]

theorem dist_eq_log_kleinChordCrossRatio {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a ≠ b) {z w : ℍ}
    (hz : halfPlaneKleinCoordinate z ∈ openSegment ℝ a b)
    (hw : halfPlaneKleinCoordinate w ∈ openSegment ℝ a b) :
    dist z w = |Real.log (kleinChordCrossRatio a
      (halfPlaneKleinCoordinate z) (halfPlaneKleinCoordinate w) b)| / 2 := by
  rw [openSegment_eq_image_lineMap] at hz hw
  obtain ⟨t, ht, htz⟩ := hz
  obtain ⟨u, hu, huw⟩ := hw
  have hr : kleinChordCrossRatio a (halfPlaneKleinCoordinate z) (halfPlaneKleinCoordinate w) b =
      u * (1 - t) / (t * (1 - u)) := by
    simp only [kleinChordCrossRatio, ← htz, ← huw, dist_lineMap_left, dist_right_lineMap,
      Real.norm_eq_abs, abs_of_pos ht.1, abs_of_pos hu.1, abs_of_pos (sub_pos.mpr ht.2),
      abs_of_pos (sub_pos.mpr hu.2)]
    field_simp [(dist_pos.mpr hab).ne', ht.1.ne', (sub_pos.mpr hu.2).ne']
  rw [hr]
  exact dist_chord_parameters ha hb z w ht hu htz.symm huw.symm

theorem exists_kleinChordCrossRatio_of_carrier (L : HalfPlaneLine) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ a ≠ b ∧
      halfPlaneKleinCoordinate '' L.carrier = openSegment ℝ a b ∧
      ∀ z ∈ L.carrier, ∀ w ∈ L.carrier, dist z w = |Real.log (kleinChordCrossRatio a
        (halfPlaneKleinCoordinate z) (halfPlaneKleinCoordinate w) b)| / 2 := by
  obtain ⟨a', b', hab', ha', hb', hpair⟩ := L.toDiscLine.exists_idealEndpoints_pair
  obtain ⟨a, ha, rfl⟩ := ha'
  obtain ⟨b, hb, rfl⟩ := hb'
  have haN : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
  have hbN : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
  let p := Complex.UnitClosedDisc.mk a haN.le
  let q := Complex.UnitClosedDisc.mk b hbN.le
  have hab : a ≠ b := fun h => hab' (congrArg ((↑) : ℂ → OnePoint ℂ) h)
  have hpq : p ≠ q := fun h => hab' (congrArg closedDiscToExtended h)
  have hp : p ∈ L.toDiscLine.closedCarrier := by
    apply (L.toDiscLine.closedCarrier_mem_ideal_iff p haN).mpr
    rw [hpair]
    exact mem_insert _ _
  have hq : q ∈ L.toDiscLine.closedCarrier := by
    apply (L.toDiscLine.closedCarrier_mem_ideal_iff q hbN).mpr
    rw [hpair]
    exact mem_insert_of_mem _ (mem_singleton _)
  have haK : closedKleinCoordinate p = a :=
    congrArg (fun x : 𝕔𝔻 => (x : ℂ)) (closedPoincareToKlein_ideal_fixed p haN)
  have hbK : closedKleinCoordinate q = b :=
    congrArg (fun x : 𝕔𝔻 => (x : ℂ)) (closedPoincareToKlein_ideal_fixed q hbN)
  have hchord : closedKleinCoordinate '' L.toDiscLine.closedCarrier = segment ℝ a b := by
    rw [← closedModelDiscHSegment_ideal_endpoints L.toDiscLine p q haN hbN hpq hp hq,
      closedKlein_image_closedModelDiscHSegment, haK, hbK]
  have hmem (z : ℍ) : z ∈ L.carrier ↔ halfPlaneKleinCoordinate z ∈ openSegment ℝ a b := by
    have hs : z ∈ L.carrier ↔ halfPlaneKleinCoordinate z ∈ segment ℝ a b := by
      rw [← hchord]
      change z ∈ L.carrier ↔ closedKleinCoordinate (discToClosedModel (halfPlaneToDisc z)) ∈ _
      rw [closedKleinCoordinate_injective.mem_set_image, DiscLine.closedCarrier_mem_interior_iff,
        L.toDiscLine_carrier, L.mem_discCarrier, discToHalfPlane_halfPlaneToDisc]
    have hn : ‖halfPlaneKleinCoordinate z‖ < 1 := (poincareToKlein (halfPlaneToDisc z)).norm_lt_one
    exact ⟨fun hz => mem_openSegment_of_ne_left_right (fun he => hn.ne (he ▸ haN))
      (fun he => hn.ne (he ▸ hbN)) (hs.mp hz),
      fun hz => hs.mpr (openSegment_subset_segment ℝ _ _ hz)⟩
  have himage : halfPlaneKleinCoordinate '' L.carrier = openSegment ℝ a b := by
    apply subset_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact (hmem z).mp hz
    · intro x hx
      have hball : x ∈ Metric.ball (0 : ℂ) 1 := openSegment_subset_ball_of_ne
        (mem_closedBall_zero_iff.mpr haN.le) (mem_closedBall_zero_iff.mpr hbN.le) hab hx
      rw [← range_halfPlaneKleinCoordinate] at hball
      obtain ⟨z, rfl⟩ := hball
      exact mem_image_of_mem _ ((hmem z).mpr hx)
  exact ⟨a, b, haN, hbN, hab, himage, fun z hz w hw =>
    dist_eq_log_kleinChordCrossRatio haN hbN hab ((hmem z).mp hz) ((hmem w).mp hw)⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity
