module

public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.NonexpandingRetracts
public import Mathlib.Topology.Sequences

/-! Jointly continuous interpolation by the native hyperbolic distance ratio.
Existence uses genuine unit-speed geodesics; uniqueness uses actual segments.
Properness and the two closed distance constraints prove joint continuity.
Consequently every genuine native isometry preserves this same interpolation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Hyperbolic

theorem exists_halfPlane_distance_interpolant (t : I) (x y : ℍ) :
    ∃ z : ℍ, dist x z = t.val * dist x y ∧ dist z y = (1 - t.val) * dist x y := by
  by_cases hxy : x = y
  · subst y
    exact ⟨x, by simp, by simp⟩
  · have hx : x ∈ closedHSegment x y :=
      mem_closedHSegment_of_dist_triangle_eq hxy (by rw [dist_self, zero_add])
    obtain ⟨γ, hγ, a, b, hab, ha, hb, -⟩ := hx
    let c := a + t.val * (b - a)
    have hac : a ≤ c := by dsimp [c]; nlinarith [t.property.1, mul_nonneg t.property.1 (sub_nonneg.mpr hab)]
    have hcb : c ≤ b := by
      dsimp [c]
      nlinarith [t.property.2, mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hab)]
    refine ⟨γ c, ?_, ?_⟩
    · rw [← ha, ← hb, hγ.1.dist_eq, hγ.1.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hac), abs_of_nonpos (sub_nonpos.mpr hab)]
      dsimp [c]
      ring
    · rw [← ha, ← hb, hγ.1.dist_eq, hγ.1.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hcb), abs_of_nonpos (sub_nonpos.mpr hab)]
      dsimp [c]
      ring

/-- The point at the given fraction of the actual native geodesic distance. -/
def halfPlaneGeodesicInterpolation (t : I) (x y : ℍ) : ℍ :=
  (exists_halfPlane_distance_interpolant t x y).choose

theorem halfPlaneGeodesicInterpolation_dist_left (t : I) (x y : ℍ) :
    dist x (halfPlaneGeodesicInterpolation t x y) = t.val * dist x y :=
  (exists_halfPlane_distance_interpolant t x y).choose_spec.1

theorem halfPlaneGeodesicInterpolation_dist_right (t : I) (x y : ℍ) :
    dist (halfPlaneGeodesicInterpolation t x y) y = (1 - t.val) * dist x y :=
  (exists_halfPlane_distance_interpolant t x y).choose_spec.2

/-- The two actual distance constraints uniquely specify the point. -/
theorem halfPlaneGeodesicInterpolation_unique (t : I) (x y z : ℍ)
    (hleft : dist x z = t.val * dist x y)
    (hright : dist z y = (1 - t.val) * dist x y) :
    z = halfPlaneGeodesicInterpolation t x y := by
  by_cases hxy : x = y
  · subst y
    have hz : x = z := dist_eq_zero.mp (by simpa only [dist_self, mul_zero] using hleft)
    have hq : x = halfPlaneGeodesicInterpolation t x x := dist_eq_zero.mp
      (by simpa only [dist_self, mul_zero] using halfPlaneGeodesicInterpolation_dist_left t x x)
    exact hz.symm.trans hq
  · apply eq_of_mem_closedHSegment_of_left_distance_eq
    · apply mem_closedHSegment_of_dist_triangle_eq hxy
      rw [hleft, hright]
      ring
    · apply mem_closedHSegment_of_dist_triangle_eq hxy
      rw [halfPlaneGeodesicInterpolation_dist_left, halfPlaneGeodesicInterpolation_dist_right]
      ring
    · rw [hleft, halfPlaneGeodesicInterpolation_dist_left]

@[simp] theorem halfPlaneGeodesicInterpolation_zero (x y : ℍ) :
    halfPlaneGeodesicInterpolation 0 x y = x :=
  (dist_eq_zero.mp (by simpa using halfPlaneGeodesicInterpolation_dist_left 0 x y)).symm

@[simp] theorem halfPlaneGeodesicInterpolation_one (x y : ℍ) :
    halfPlaneGeodesicInterpolation 1 x y = y :=
  dist_eq_zero.mp (by simpa using halfPlaneGeodesicInterpolation_dist_right 1 x y)

@[simp] theorem halfPlaneGeodesicInterpolation_self (t : I) (x : ℍ) :
    halfPlaneGeodesicInterpolation t x x = x :=
  (dist_eq_zero.mp (by simpa using halfPlaneGeodesicInterpolation_dist_left t x x)).symm

theorem halfPlaneGeodesicInterpolation_mem_segment (t : I) (x y : ℍ) :
    halfPlaneGeodesicInterpolation t x y ∈ closedHSegment x y := by
  by_cases hxy : x = y
  · subst y
    simp only [halfPlaneGeodesicInterpolation_self, closedHSegment_self, mem_singleton_iff]
  · apply mem_closedHSegment_of_dist_triangle_eq hxy
    rw [halfPlaneGeodesicInterpolation_dist_left, halfPlaneGeodesicInterpolation_dist_right]
    ring

/-- Every native isometry preserves the actual distance-ratio parameter. -/
theorem halfPlaneGeodesicInterpolation_isometry (f : ℍ → ℍ) (hf : Isometry f)
    (t : I) (x y : ℍ) :
    f (halfPlaneGeodesicInterpolation t x y) = halfPlaneGeodesicInterpolation t (f x) (f y) := by
  apply halfPlaneGeodesicInterpolation_unique
  · rw [hf.dist_eq, hf.dist_eq, halfPlaneGeodesicInterpolation_dist_left]
  · rw [hf.dist_eq, hf.dist_eq, halfPlaneGeodesicInterpolation_dist_right]

/-- Joint continuity includes coincident endpoints. No discontinuous choice
of a unit-speed axis or its normalizing matrix enters the resulting map. -/
theorem continuous_halfPlaneGeodesicInterpolation :
    Continuous (fun p : I × (ℍ × ℍ) => halfPlaneGeodesicInterpolation p.1 p.2.1 p.2.2) := by
  let F : I × (ℍ × ℍ) → ℍ := fun p => halfPlaneGeodesicInterpolation p.1 p.2.1 p.2.2
  apply continuous_iff_continuousAt.mpr
  intro a
  let B := Metric.closedBall a.2.1 (dist a.2.1 a.2.2 + 1)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hlim : Tendsto (fun p : I × (ℍ × ℍ) => dist a.2.1 p.2.1 + dist p.2.1 p.2.2)
      (𝓝 a) (𝓝 (dist a.2.1 a.2.2)) := by
    have hh : Continuous (fun p : I × (ℍ × ℍ) => dist a.2.1 p.2.1 + dist p.2.1 p.2.2) := by fun_prop
    simpa only [dist_self, zero_add] using hh.continuousAt.tendsto (x := a)
  have hbound : ∀ᶠ p in 𝓝 a, F p ∈ B := by
    have hh := hlim.eventually (Iio_mem_nhds (by linarith : dist a.2.1 a.2.2 < dist a.2.1 a.2.2 + 1))
    filter_upwards [hh] with p hp
    change dist (F p) a.2.1 ≤ dist a.2.1 a.2.2 + 1
    rw [dist_comm]
    have ht : dist p.2.1 (F p) ≤ dist p.2.1 p.2.2 := by
      rw [halfPlaneGeodesicInterpolation_dist_left]
      exact mul_le_of_le_one_left dist_nonneg p.1.property.2
    have htri := dist_triangle a.2.1 p.2.1 (F p)
    change dist a.2.1 p.2.1 + dist p.2.1 p.2.2 < dist a.2.1 a.2.2 + 1 at hp
    linarith
  apply hB.tendsto_nhds_of_unique_mapClusterPt hbound
  intro b _hb hcluster
  obtain ⟨ψ, hFψ, hψ⟩ := hcluster.exists_seq_tendsto
  have htψ : Tendsto (fun n => (ψ n).1.val) atTop (𝓝 a.1.val) :=
    ((continuous_subtype_val.comp continuous_fst).tendsto a).comp hψ
  have hxψ : Tendsto (fun n => (ψ n).2.1) atTop (𝓝 a.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto a).comp hψ
  have hyψ : Tendsto (fun n => (ψ n).2.2) atTop (𝓝 a.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto a).comp hψ
  have hleftLim := hxψ.dist hFψ
  have hrightLim := hFψ.dist hyψ
  have hleftFn : (fun n => dist (ψ n).2.1 (F (ψ n))) =
      (fun n => (ψ n).1.val * dist (ψ n).2.1 (ψ n).2.2) :=
    funext (fun n => halfPlaneGeodesicInterpolation_dist_left (ψ n).1 (ψ n).2.1 (ψ n).2.2)
  have hrightFn : (fun n => dist (F (ψ n)) (ψ n).2.2) =
      (fun n => (1 - (ψ n).1.val) * dist (ψ n).2.1 (ψ n).2.2) :=
    funext (fun n => halfPlaneGeodesicInterpolation_dist_right (ψ n).1 (ψ n).2.1 (ψ n).2.2)
  change Tendsto (fun n => dist (ψ n).2.1 (F (ψ n))) atTop (𝓝 (dist a.2.1 b)) at hleftLim
  change Tendsto (fun n => dist (F (ψ n)) (ψ n).2.2) atTop (𝓝 (dist b a.2.2)) at hrightLim
  rw [hleftFn] at hleftLim
  rw [hrightFn] at hrightLim
  exact halfPlaneGeodesicInterpolation_unique a.1 a.2.1 a.2.2 b
    (tendsto_nhds_unique hleftLim (htψ.mul (hxψ.dist hyψ)))
    (tendsto_nhds_unique hrightLim ((tendsto_const_nhds.sub htψ).mul (hxψ.dist hyψ)))

end LowDimensionalTopology.Geometry.Hyperbolic
