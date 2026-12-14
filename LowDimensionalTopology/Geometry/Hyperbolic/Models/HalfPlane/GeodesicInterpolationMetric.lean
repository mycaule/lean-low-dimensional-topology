module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.GeodesicInterpolation
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalMetricVariation

/-! The same continuous, isometry-equivariant native interpolation is a
constant-speed path of exact hyperbolic length, including coincident endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The actual distance-ratio interpolation has constant native speed. -/
theorem halfPlaneGeodesicInterpolation_dist (s t : I) (x y : ℍ) :
    dist (halfPlaneGeodesicInterpolation s x y) (halfPlaneGeodesicInterpolation t x y) =
      |s.val - t.val| * dist x y := by
  by_cases hxy : x = y
  · subst y
    simp only [halfPlaneGeodesicInterpolation_self, dist_self, mul_zero]
  · have hx : x ∈ closedHSegment x y :=
      mem_closedHSegment_of_dist_triangle_eq hxy (by rw [dist_self, zero_add])
    obtain ⟨γ, hγ, a, b, hab, ha, hb, -⟩ := hx
    have hformula (r : I) : halfPlaneGeodesicInterpolation r x y = γ (a + r.val * (b - a)) := by
      have har : a ≤ a + r.val * (b - a) := by
        nlinarith [mul_nonneg r.property.1 (sub_nonneg.mpr hab)]
      have hrb : a + r.val * (b - a) ≤ b := by
        nlinarith [mul_nonneg (sub_nonneg.mpr r.property.2) (sub_nonneg.mpr hab)]
      apply Eq.symm
      apply halfPlaneGeodesicInterpolation_unique
      · rw [← ha, ← hb, hγ.1.dist_eq, hγ.1.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr har), abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
      · rw [← ha, ← hb, hγ.1.dist_eq, hγ.1.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hrb), abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
    have hd : dist x y = b - a := by
      rw [← ha, ← hb, hγ.1.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    rw [hformula s, hformula t, hγ.1.dist_eq, Real.dist_eq, hd]
    rw [show a + s.val * (b - a) - (a + t.val * (b - a)) = (s.val - t.val) * (b - a) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]

/-- A canonical genuine path along the same actual hyperbolic segment. -/
def halfPlaneGeodesicPath (x y : ℍ) : Path x y where
  toFun t := halfPlaneGeodesicInterpolation t x y
  continuous_toFun := continuous_halfPlaneGeodesicInterpolation.comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  source' := halfPlaneGeodesicInterpolation_zero x y
  target' := halfPlaneGeodesicInterpolation_one x y

theorem halfPlaneGeodesicPath_mem {S : Set ℍ} (hS : HConvex S)
    {x y : ℍ} (hx : x ∈ S) (hy : y ∈ S) (t : I) : halfPlaneGeodesicPath x y t ∈ S :=
  hS x hx y hy (halfPlaneGeodesicInterpolation_mem_segment t x y)

/-- The whole actual path has exactly the endpoint distance as its variation. -/
theorem halfPlaneGeodesicPath_variation (x y : ℍ) :
    eVariationOn (halfPlaneGeodesicPath x y) univ = edist x y := by
  let φ : I → ℝ := fun t => dist x y * t.val
  have hpair (s t : I) :
      edist (halfPlaneGeodesicPath x y s) (halfPlaneGeodesicPath x y t) = edist (φ s) (φ t) := by
    rw [edist_dist, edist_dist]
    apply congrArg ENNReal.ofReal
    change dist (halfPlaneGeodesicInterpolation s x y) (halfPlaneGeodesicInterpolation t x y) = _
    rw [halfPlaneGeodesicInterpolation_dist, Real.dist_eq]
    change |s.val - t.val| * dist x y = |dist x y * s.val - dist x y * t.val|
    rw [← mul_sub, abs_mul, abs_of_nonneg dist_nonneg, mul_comm]
  have hvar := Auxiliary.Topology.eVariationOn_eq_of_pair_edist_eq
    (halfPlaneGeodesicPath x y) φ univ (fun s _ t _ => hpair s t)
  have hmono : Monotone φ := by
    intro s t hst
    exact mul_le_mul_of_nonneg_left hst dist_nonneg
  have hv := (hmono.monotoneOn univ).eVariationOn_eq
    (a := (0 : I)) (b := 1) (mem_univ _) (mem_univ _)
  have hI : Icc (0 : I) 1 = univ := eq_univ_iff_forall.mpr (fun _ => ⟨bot_le, le_top⟩)
  rw [hI, inter_univ] at hv
  have hφ₀ : φ 0 = 0 := by change dist x y * (0 : ℝ) = 0; exact mul_zero _
  have hφ₁ : φ 1 = dist x y := by change dist x y * (1 : ℝ) = dist x y; exact mul_one _
  rw [hφ₀, hφ₁, sub_zero] at hv
  rw [edist_dist]
  exact hvar.trans hv

end LowDimensionalTopology.Geometry.Hyperbolic
