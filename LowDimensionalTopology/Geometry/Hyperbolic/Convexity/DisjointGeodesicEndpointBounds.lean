/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.LineDistances

/-!
# Endpoint bounds for segments between ultraparallel geodesics

Disjoint ideal endpoints are used explicitly. Normalizing the genuine common
perpendicular makes the two lines concentric semicircles, where their literal
point-line distance formula controls each endpoint's arclength parameter.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem concentric_cosh_distance (s : ℝ) (hs : 0 < s) (p z : ℍ)
    (hp0 : p.re = 0) (hp : ‖(p : ℂ)‖ = s) (hz : ‖(z : ℂ)‖ = s) :
    Real.cosh (dist p z) = s / z.im := by
  have hpn := norm_sub_real_sq 0 p
  simp only [Complex.ofReal_zero, sub_zero, hp, hp0, zero_pow (by norm_num : 2 ≠ 0),
    zero_add] at hpn
  have hpi : p.im = s := by nlinarith [p.im_pos]
  have hzn := norm_sub_real_sq 0 z
  simp only [Complex.ofReal_zero, sub_zero, hz] at hzn
  rw [UpperHalfPlane.cosh_dist', hp0, hpi]
  apply (div_eq_div_iff (by positivity : 2 * s * z.im ≠ 0) z.im_ne_zero).mpr
  linear_combination -z.im * hzn

private theorem concentric_cosh_distance_le_sinh (s t : ℝ) (hs : 0 < s)
    (ht : 0 < t) (hst : s ≠ t) (p z w : ℍ)
    (hp0 : p.re = 0) (hp : p ∈ (HalfPlaneLine.circle 0 s hs).carrier)
    (hz : z ∈ (HalfPlaneLine.circle 0 s hs).carrier)
    (hw : w ∈ (HalfPlaneLine.circle 0 t ht).carrier) :
    Real.cosh (dist p z) ≤ (2 * s * t / |s ^ 2 - t ^ 2|) * Real.sinh (dist z w) := by
  have hp' : ‖(p : ℂ)‖ = s := by simpa only [HalfPlaneLine.carrier,
    Complex.ofReal_zero, sub_zero, mem_ofPred_eq] using hp
  have hz' : ‖(z : ℂ)‖ = s := by simpa only [HalfPlaneLine.carrier,
    Complex.ofReal_zero, sub_zero, mem_ofPred_eq] using hz
  have hsq : s ^ 2 - t ^ 2 ≠ 0 := by
    intro he
    have he' : s ^ 2 = t ^ 2 := sub_eq_zero.mp he
    exact hst ((sq_eq_sq₀ hs.le ht.le).mp he')
  have he : Real.cosh (dist p z) = (2 * s * t / |s ^ 2 - t ^ 2|) *
      Real.sinh ((HalfPlaneLine.circle 0 t ht).pointDist z) := by
    rw [concentric_cosh_distance s hs p z hp0 hp' hz', circleLine_pointDist_sinh]
    simp only [Complex.ofReal_zero, sub_zero, hz']
    field_simp [z.im_ne_zero, ht.ne', abs_ne_zero.mpr hsq]
  rw [he]
  apply mul_le_mul_of_nonneg_left
  · exact Real.sinh_le_sinh.mpr (Metric.infDist_le_dist_of_mem hw)
  · positivity

/-- For genuinely ultraparallel complete geodesics, distance between the
endpoints controls distance of the first endpoint from a fixed point on its
line. The hypothesis includes disjoint ideal endpoints. -/
theorem HalfPlaneLine.exists_cosh_distance_le_sinh_distance
    (L M : HalfPlaneLine) (hd : L.HDisjoint M) :
    ∃ (p : ℍ) (_hp : p ∈ L.carrier) (C : ℝ), 0 < C ∧
      ∀ z ∈ L.carrier, ∀ w ∈ M.carrier,
        Real.cosh (dist p z) ≤ C * Real.sinh (dist z w) := by
  obtain ⟨N, p, q, hp, hq, _, _⟩ := L.exists_commonOrthogonal_minimum M hd
  obtain ⟨g, _, hN⟩ := N.exists_mobius_map (HalfPlaneLine.vertical 0)
  obtain ⟨L', hL⟩ := realGL_image_hLine g L
  obtain ⟨M', hM⟩ := realGL_image_hLine g M
  have hp' := L.orthogonalAt_isometry_image N L' _ (g • ·) (realGL_isometry g) hL hN hp
  have hq' := M.orthogonalAt_isometry_image N M' _ (g • ·) (realGL_isometry g) hM hN hq
  have hLc := (L'.orthogonalAt_iff_coefficients _ _ hp'.1 hp'.2.1).mp hp'
  have hMc := (M'.orthogonalAt_iff_coefficients _ _ hq'.1 hq'.2.1).mp hq'
  cases L' with
  | vertical a => exact hLc.elim
  | circle a s hs =>
    change a = 0 at hLc
    subst a
    cases M' with
    | vertical b => exact hMc.elim
    | circle b t ht =>
      change b = 0 at hMc
      subst b
      have hst : s ≠ t := by
        intro he
        subst t
        have hpM : g • p ∈ (g • · : ℍ → ℍ) '' M.carrier := by
          rw [hM]
          exact hp'.1
        obtain ⟨w, hw, hwp⟩ := hpM
        have hwp' : w = p := (realGL_isometry g).injective hwp
        exact Set.disjoint_left.mp hd.2.2 hp.1 (hwp' ▸ hw)
      have hsq : s ^ 2 - t ^ 2 ≠ 0 := by
        intro he
        exact hst ((sq_eq_sq₀ hs.le ht.le).mp (sub_eq_zero.mp he))
      refine ⟨p, hp.1, 2 * s * t / |s ^ 2 - t ^ 2|, by positivity, ?_⟩
      intro z hz w hw
      have hz' : g • z ∈ (HalfPlaneLine.circle 0 s hs).carrier :=
        hL ▸ mem_image_of_mem _ hz
      have hw' : g • w ∈ (HalfPlaneLine.circle 0 t ht).carrier :=
        hM ▸ mem_image_of_mem _ hw
      have he := concentric_cosh_distance_le_sinh s t hs ht hst
        (g • p) (g • z) (g • w) hp'.2.1 hp'.1 hz' hw'
      simpa only [realGL_distance] using he

private theorem abs_le_add_log_of_cosh_le_mul_sinh (r d C : ℝ) (hC : 0 < C)
    (h : Real.cosh r ≤ C * Real.sinh d) : |r| ≤ d + Real.log C := by
  have hr : Real.exp |r| ≤ 2 * Real.cosh r := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|r|)]
  have hd : 2 * Real.sinh d ≤ Real.exp d := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-d)]
  have he : Real.exp |r| ≤ C * Real.exp d := by nlinarith
  have hl := Real.log_le_log (Real.exp_pos |r|) he
  rw [Real.log_exp, Real.log_mul hC.ne' (Real.exp_pos d).ne', Real.log_exp] at hl
  linarith

/-- Arclength along either of two genuinely ultraparallel geodesics is
bounded by their endpoint distance plus one fixed constant. -/
theorem geodesicParams_exists_endpoint_distance_bound {α β : ℝ → ℍ}
    (hα : IsHGeodesicParam α) (hβ : IsHGeodesicParam β)
    (L M : HalfPlaneLine) (hL : range α = L.carrier) (hM : range β = M.carrier)
    (hd : L.HDisjoint M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      |s| ≤ dist (α s) (β t) + C ∧ |t| ≤ dist (α s) (β t) + C := by
  obtain ⟨p, hp, A, hA, hAp⟩ := L.exists_cosh_distance_le_sinh_distance M hd
  obtain ⟨q, hq, B, hB, hBq⟩ := M.exists_cosh_distance_le_sinh_distance L
    ⟨hd.1.symm, hd.2.1.symm, hd.2.2.symm⟩
  obtain ⟨u, rfl⟩ := hL.symm ▸ hp
  obtain ⟨v, rfl⟩ := hM.symm ▸ hq
  let C := |u| + |v| + |Real.log A| + |Real.log B|
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro s t
  have hs : |u - s| ≤ dist (α s) (β t) + Real.log A := by
    apply abs_le_add_log_of_cosh_le_mul_sinh (u - s) _ A hA
    have he := hAp (α s) (hL ▸ mem_range_self s) (β t) (hM ▸ mem_range_self t)
    simpa only [hα.1.dist_eq, Real.dist_eq, Real.cosh_abs] using he
  have ht : |v - t| ≤ dist (α s) (β t) + Real.log B := by
    apply abs_le_add_log_of_cosh_le_mul_sinh (v - t) _ B hB
    have he := hBq (β t) (hM ▸ mem_range_self t) (α s) (hL ▸ mem_range_self s)
    simpa only [hβ.1.dist_eq, Real.dist_eq, Real.cosh_abs, dist_comm (β t) (α s)] using he
  have hsu : |s| ≤ |u - s| + |u| := by
    have he : s = u - (u - s) := by ring
    calc
      |s| = |u - (u - s)| := congrArg abs he
      _ ≤ |u| + |u - s| := abs_sub _ _
      _ = |u - s| + |u| := add_comm _ _
  have htv : |t| ≤ |v - t| + |v| := by
    have he : t = v - (v - t) := by ring
    calc
      |t| = |v - (v - t)| := congrArg abs he
      _ ≤ |v| + |v - t| := abs_sub _ _
      _ = |v - t| + |v| := add_comm _ _
  dsimp only [C]
  constructor <;> linarith [le_abs_self (Real.log A), le_abs_self (Real.log B),
    abs_nonneg u, abs_nonneg v, abs_nonneg (Real.log A), abs_nonneg (Real.log B)]

/-- A uniform endpoint-parameter bound on every distance sublevel between
two actual unit-speed ultraparallel lines. -/
theorem geodesicParams_sublevel_parameters_bounded {α β : ℝ → ℍ}
    (hα : IsHGeodesicParam α) (hβ : IsHGeodesicParam β)
    (L M : HalfPlaneLine) (hL : range α = L.carrier) (hM : range β = M.carrier)
    (hd : L.HDisjoint M) :
    ∀ K : ℝ, ∃ R : ℝ, ∀ u v : ℝ,
      dist (α u) (β v) ≤ K → |u| ≤ R ∧ |v| ≤ R := by
  obtain ⟨C, _, hC⟩ := geodesicParams_exists_endpoint_distance_bound hα hβ L M hL hM hd
  intro K
  refine ⟨K + C, ?_⟩
  intro u v huv
  obtain ⟨hu, hv⟩ := hC u v
  constructor <;> linarith

end LowDimensionalTopology.Geometry.Hyperbolic
