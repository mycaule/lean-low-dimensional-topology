module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleClosedGeodesic
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import LowDimensionalTopology.Geometry.Surfaces.Topology.SimpleCircleLiftIntersectionCount
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.AxisPeriodicGeodesic
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.CanonicalRegion.CollarWidth

/-! The original simple full period is an actual injective half-open axis period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A simple original geodesic retains its full deck element, actual
unit-speed covering axis, positive original length, and injective projection
on every half-open period of that same axis. -/
theorem OriginalClosedGeodesic.exists_simple_unit_axis_period
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (r : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hB : realSLMobius B ≠ 1) (htB : 4 < (Matrix.trace B.val) ^ 2),
      B ∈ Γ ∧ LiZhongQC.Covers M.halfPlaneCover B r.toLoop ∧
      ∃ γ : ℝ → ℍ, IsHGeodesicParam γ ∧
        range γ = (hHyperbolicAxis B hB htB).carrier ∧
        M.halfPlaneCover '' range γ = range r.curve ∧
        (∀ t : ℝ, γ (t + r.length.toReal) = B • γ t) ∧
        ∀ a : ℝ, InjOn (M.halfPlaneCover ∘ γ) (Ico a (a + r.length.toReal)) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨B, hB, htB, hBΓ, hcov, _hs, hfiber⟩ :=
    r.exists_canonical_collar_fibers_of_circle_injective hp hr
  obtain ⟨γ, hγ, hrange, hT, hperiod⟩ := exists_unitSpeed_axis_with_actual_period B hB htB
  let T := hTranslationLength (hSLIsometry B)
  have hlength : r.length.toReal = T := by
    rw [r.length_eq_translationLength_of_covers hp B hBΓ htB hcov,
      ENNReal.toReal_ofReal hT.le]
  have hinside (t : ℝ) : γ t ∈ hCanonicalRegion B := by
    rw [canonical_region_hyperbolic_tube B ((realSLMobius_hyperbolic_iff B hB).mpr htB)]
    change Metric.infDist (γ t) (hHyperbolicAxis B hB htB).carrier <
      collarHalfWidth (hTranslationLength (hSLIsometry B))
    rw [Metric.infDist_zero_of_mem (hrange ▸ mem_range_self t)]
    exact collarHalfWidth_pos hT
  have hint (n : ℤ) (s : ℝ) : B ^ n • γ s = γ (s + (n : ℝ) * T) := by
    let F : ℝ → ℍ := fun v => γ (s + v * T)
    have hFper (v : ℝ) : F (v + 1) = B • F v := by
      change γ (s + (v + 1) * T) = B • γ (s + v * T)
      rw [show s + (v + 1) * T = (s + v * T) + T by ring]
      exact hperiod _
    simpa only [F, zero_mul, add_zero, zero_add] using
      circleLift_integer_equivariance B F hFper n 0
  refine ⟨B, hB, htB, hBΓ, hcov, γ, hγ, hrange, ?_, ?_, ?_⟩
  · rw [hrange]
    exact (r.trace_eq_axis_image_of_covers hp B hBΓ hB htB hcov).symm
  · intro t
    rw [hlength]
    exact hperiod t
  · intro a s hs t ht hst
    obtain ⟨n, hn⟩ := (hfiber (γ s) (hinside s) (γ t) (hinside t)).mp hst
    have htime : t = s + (n : ℝ) * T := hγ.1.injective (hn.trans (hint n s))
    rw [hlength] at hs ht
    rcases lt_trichotomy n 0 with hnneg | hnzero | hnpos
    · have hnR : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have hmul := mul_le_mul_of_nonneg_right hnR hT.le
      change (n : ℝ) * T ≤ -1 * T at hmul
      exfalso
      linarith [hs.2, ht.1]
    · simpa only [hnzero, Int.cast_zero, zero_mul, add_zero] using htime.symm
    · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hmul := mul_le_mul_of_nonneg_right hnR hT.le
      change 1 * T ≤ (n : ℝ) * T at hmul
      exfalso
      linarith [hs.1, ht.2]

end LowDimensionalTopology.Geometry.Surfaces
