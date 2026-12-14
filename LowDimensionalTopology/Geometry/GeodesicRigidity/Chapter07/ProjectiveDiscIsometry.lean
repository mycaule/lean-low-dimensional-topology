module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.ProjectiveChordCrossRatio
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue

public section

open Set Metric AffineMap
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

open LowDimensionalTopology.Geometry.Hyperbolic

private theorem continuous_projective_rows (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous fun z => A.mulVec (complexAffineLift z) := by
  have h : Continuous complexAffineLift := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im
    · exact continuous_const
  exact (show Continuous (fun _ : ℂ => A) from continuous_const).matrix_mulVec h

private theorem projectiveDenominator_div_pos (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hD : ∀ z ∈ closedBall (0 : ℂ) 1, projectiveAffineDenominator A z ≠ 0)
    {a b : ℂ} (ha : a ∈ closedBall 0 1) (hb : b ∈ closedBall 0 1) :
    0 < projectiveAffineDenominator A a / projectiveAffineDenominator A b := by
  let d := projectiveAffineDenominator A
  have hc : Continuous d := (continuous_apply (2 : Fin 3)).comp (continuous_projective_rows A)
  have hsep {u v : ℂ} (hu : u ∈ closedBall 0 1) (hv : v ∈ closedBall 0 1)
      (hu' : d u < 0) (hv' : 0 < d v) : False := by
    obtain ⟨x, hx, hzero⟩ := (convex_closedBall (0 : ℂ) 1).isPreconnected.intermediate_value
      hu hv hc.continuousOn (show (0 : ℝ) ∈ Icc (d u) (d v) from ⟨hu'.le, hv'.le⟩)
    exact hD x hx hzero
  apply div_pos_iff.mpr
  rcases lt_or_gt_of_ne (hD a ha) with ha' | ha' <;>
    rcases lt_or_gt_of_ne (hD b hb) with hb' | hb'
  · exact Or.inr ⟨ha', hb'⟩
  · exact (hsep ha hb ha' hb').elim
  · exact (hsep hb ha hb' ha').elim
  · exact Or.inl ⟨ha', hb'⟩

private theorem projectiveAffineImage_mapsTo_openSegment (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hD : ∀ z ∈ closedBall (0 : ℂ) 1, projectiveAffineDenominator A z ≠ 0)
    {a b : ℂ} (ha : a ∈ closedBall 0 1) (hb : b ∈ closedBall 0 1) :
    MapsTo (projectiveAffineImage A) (openSegment ℝ a b)
      (openSegment ℝ (projectiveAffineImage A a) (projectiveAffineImage A b)) := by
  intro x hx
  have hxc := (convex_closedBall (0 : ℂ) 1).segment_subset ha hb
    (openSegment_subset_segment ℝ a b hx)
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  let x := lineMap a b t
  let d := projectiveAffineDenominator A
  obtain ⟨himage, hcomplement⟩ := lineMap_of_homogeneous_images A t
    (mulVec_complexAffineLift A a (hD a ha)) (mulVec_complexAffineLift A b (hD b hb))
    (mulVec_complexAffineLift A x (hD x hxc)) (hD x hxc)
  have hl : 0 < 1 - t * d b / d x := by
    rw [hcomplement, mul_div_assoc]
    exact mul_pos (sub_pos.mpr ht.2) (projectiveDenominator_div_pos A hD ha hxc)
  have hr : 0 < t * d b / d x := by
    rw [mul_div_assoc]
    exact mul_pos ht.1 (projectiveDenominator_div_pos A hD hb hxc)
  rw [himage]
  exact lineMap_mem_openSegment ℝ _ _ ⟨hr, sub_pos.mp hl⟩

variable (A : Matrix.GeneralLinearGroup (Fin 3) ℝ)
  (hD : ∀ z ∈ ball (0 : ℂ) 1, projectiveAffineDenominator A.val z ≠ 0)
  (hMaps : MapsTo (projectiveAffineImage A.val) (ball 0 1) (ball 0 1))

include hD hMaps in
theorem projectiveAffineImage_closedDisc (z : ℂ) (hz : z ∈ closedBall 0 1) :
    projectiveAffineDenominator A.val z ≠ 0 ∧ projectiveAffineImage A.val z ∈ closedBall 0 1 := by
  let v := fun x : ℂ => A.val.mulVec (complexAffineLift x)
  let n : ℂ → ℂ := fun x => ⟨v x 0, v x 1⟩
  let d := projectiveAffineDenominator A.val
  let P := projectiveAffineImage A.val
  have hc (i : Fin 3) : Continuous fun x => v x i :=
    (continuous_apply i).comp (continuous_projective_rows A.val)
  have hn : Continuous n := by
    simp only [n, Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp (hc 0)).add
      ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)
  have hnum (x : ℂ) (hx : d x ≠ 0) : n x = d x • P x := by
    have h := mulVec_complexAffineLift A.val x hx
    apply Complex.ext
    · rw [Complex.smul_re]
      exact congrFun h 0
    · rw [Complex.smul_im]
      exact congrFun h 1
  have hi (x : ℂ) (hx : x ∈ ball 0 1) : ‖n x‖ ≤ |d x| := by
    rw [hnum x (hD x hx), norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (mem_ball_zero_iff.mp (hMaps hx)).le
  have hb : ‖n z‖ ≤ |d z| := by
    apply le_on_closure hi hn.norm.continuousOn (continuous_abs.comp (hc 2)).continuousOn
    rwa [closure_ball (0 : ℂ) one_ne_zero]
  have hdz : d z ≠ 0 := by
    intro hzero
    have hnz : n z = 0 := norm_le_zero_iff.mp (by simpa only [hzero, abs_zero] using hb)
    have hvz : v z = 0 := by
      funext i
      fin_cases i
      · exact congrArg Complex.re hnz
      · exact congrArg Complex.im hnz
      · exact hzero
    have h : complexAffineLift z = 0 :=
      Matrix.mulVec_injective_of_isUnit A.isUnit (hvz.trans (Matrix.mulVec_zero A.val).symm)
    exact one_ne_zero (show (1 : ℝ) = 0 from congrFun h (2 : Fin 3))
  refine ⟨hdz, mem_closedBall_zero_iff.mpr ?_⟩
  rw [hnum z hdz, norm_smul, Real.norm_eq_abs] at hb
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr hdz)).mp
  simpa only [mul_one] using hb

variable (hSurj : SurjOn (projectiveAffineImage A.val) (ball 0 1) (ball 0 1))

include hD hMaps hSurj in
theorem projectiveAffineImage_mapsTo_unitCircle :
    MapsTo (projectiveAffineImage A.val) (sphere 0 1) (sphere 0 1) := by
  intro z hz
  obtain ⟨hzd, hzc⟩ := projectiveAffineImage_closedDisc A hD hMaps z (sphere_subset_closedBall hz)
  refine mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp hzc)
    (le_of_not_gt ?_))
  intro hin
  obtain ⟨w, hw, he⟩ := hSurj (mem_ball_zero_iff.mpr hin)
  have hwz := projectiveAffineImage_injOn A (hD w hw) hzd he
  rw [hwz] at hw
  exact (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hz)

include hD hMaps hSurj in
theorem isometry_of_projectiveAffineImage_unitDisc {F : ℍ → ℍ}
    (hF : ∀ z, halfPlaneKleinCoordinate (F z) =
      projectiveAffineImage A.val (halfPlaneKleinCoordinate z)) : Isometry F := by
  let P := projectiveAffineImage A.val
  let K := halfPlaneKleinCoordinate
  have hclosed := projectiveAffineImage_closedDisc A hD hMaps
  have hcircle := projectiveAffineImage_mapsTo_unitCircle A hD hMaps hSurj
  have hfinite (z : ℍ) : projectiveAffineDenominator A.val (K z) ≠ 0 := by
    apply hD
    rw [← range_halfPlaneKleinCoordinate]
    exact ⟨z, rfl⟩
  apply Isometry.of_dist_eq
  intro z w
  by_cases hzw : z = w
  · subst w
    simp only [dist_self]
  obtain ⟨L, hzL, hwL⟩ := exists_halfPlaneLine_through z w hzw
  obtain ⟨a, b, ha, hb, hab, hL, hdist⟩ := exists_kleinChordCrossRatio_of_carrier L
  have hac : a ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr ha.le
  have hbc : b ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr hb.le
  have hda := (hclosed a hac).1
  have hdb := (hclosed b hbc).1
  have ha' : ‖P a‖ = 1 := mem_sphere_zero_iff_norm.mp (hcircle (mem_sphere_zero_iff_norm.mpr ha))
  have hb' : ‖P b‖ = 1 := mem_sphere_zero_iff_norm.mp (hcircle (mem_sphere_zero_iff_norm.mpr hb))
  have hab' : P a ≠ P b := fun h => hab (projectiveAffineImage_injOn A hda hdb h)
  have hchord := projectiveAffineImage_mapsTo_openSegment A.val (fun p hp => (hclosed p hp).1)
    hac hbc
  have hmem (p : ℍ) (hp : p ∈ L.carrier) : K p ∈ openSegment ℝ a b := by
    rw [← hL]
    exact mem_image_of_mem _ hp
  have hout (p : ℍ) (hp : p ∈ L.carrier) : K (F p) ∈ openSegment ℝ (P a) (P b) := by
    change halfPlaneKleinCoordinate (F p) ∈ _
    rw [hF p]
    exact hchord (hmem p hp)
  calc
    dist (F z) (F w) = |Real.log (kleinChordCrossRatio (P a) (K (F z)) (K (F w)) (P b))| / 2 :=
      dist_eq_log_kleinChordCrossRatio ha' hb' hab' (hout z hzL) (hout w hwL)
    _ = |Real.log (kleinChordCrossRatio a (K z) (K w) b)| / 2 := by
      change |Real.log (kleinChordCrossRatio (P a) (halfPlaneKleinCoordinate (F z))
        (halfPlaneKleinCoordinate (F w)) (P b))| / 2 = _
      rw [hF z, hF w, kleinChordCrossRatio_projectiveAffineImage A hab
        (hmem z hzL) (hmem w hwL) hda (hfinite z) (hfinite w) hdb]
    _ = dist z w := (hdist z hzL w hwL).symm

include hD hMaps hSurj in
theorem exists_halfPlane_isometryEquiv_of_projectiveAffineImage :
    ∃ e : ℍ ≃ᵢ ℍ, ∀ z, halfPlaneKleinCoordinate (e z) =
      projectiveAffineImage A.val (halfPlaneKleinCoordinate z) := by
  classical
  have hin (z : ℍ) : halfPlaneKleinCoordinate z ∈ ball 0 1 := by
    rw [← range_halfPlaneKleinCoordinate]
    exact ⟨z, rfl⟩
  have hpre (z : ℍ) : ∃ w, halfPlaneKleinCoordinate w =
      projectiveAffineImage A.val (halfPlaneKleinCoordinate z) := by
    have h := hMaps (hin z)
    rwa [← range_halfPlaneKleinCoordinate] at h
  choose F hF using hpre
  have hiso := isometry_of_projectiveAffineImage_unitDisc A hD hMaps hSurj hF
  have hsur : Function.Surjective F := by
    intro y
    obtain ⟨x, hx, he⟩ := hSurj (hin y)
    rw [← range_halfPlaneKleinCoordinate] at hx
    obtain ⟨z, rfl⟩ := hx
    exact ⟨z, halfPlaneKleinCoordinate_injective ((hF z).trans he)⟩
  exact ⟨⟨Equiv.ofBijective F ⟨hiso.injective, hsur⟩, hiso⟩, hF⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity
