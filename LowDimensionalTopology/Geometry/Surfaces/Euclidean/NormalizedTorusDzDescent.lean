module

public import LowDimensionalTopology.Geometry.Surfaces.Euclidean.NormalizedTorusModel
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.HolomorphicQuadraticDifferential

/-!
# Descent of the plane differential through the normalized torus covering

The coefficients below use the preferred charts of the original quotient atlas.
They are inverse derivatives of that atlas's covering-coordinate maps, rather
than coefficients assigned in a replacement translation atlas. Lattice-fiber
invariance makes the definition independent of the selected lift.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology Module
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

namespace ComplexTorusModel

variable {b : Basis (Fin 2) ℝ ℂ} (T : ComplexTorusModel b)

/-- The given plane projection is analytic in each original quotient chart. -/
theorem chart_projection_analytic (e : OpenPartialHomeomorph ComplexTorusCarrier ℂ)
    (he : e ∈ T.surface.charts) :
    AnalyticOnNhd ℂ (e ∘ T.projection) (T.projection ⁻¹' e.source) := by
  have h := T.analytic_projection.2 (OpenPartialHomeomorph.refl ℂ) rfl e he
  simpa [riemannChartMap, riemannChartMapDomain] using h

/-- The actual covering-coordinate derivative never vanishes on its chart domain. -/
theorem chart_projection_deriv_ne_zero (e : OpenPartialHomeomorph ComplexTorusCarrier ℂ)
    (he : e ∈ T.surface.charts) (z : ℂ) (hz : T.projection z ∈ e.source) :
    deriv (e ∘ T.projection) z ≠ 0 := by
  obtain ⟨l, hzl, hl⟩ := T.covering.isLocalHomeomorph z
  let P := l.trans e
  have hfun : (P : ℂ → ℂ) = e ∘ T.projection := by
    funext w
    change e (l w) = e (T.projection w)
    rw [← hl]
  have hP : AnalyticOnNhd ℂ P P.source := by
    rw [hfun]
    apply (T.chart_projection_analytic e he).mono
    intro w hw
    change w ∈ l.source ∧ l w ∈ e.source at hw
    change T.projection w ∈ e.source
    rw [hl]
    exact hw.2
  have hzP : z ∈ P.source := by
    change z ∈ l.source ∧ l z ∈ e.source
    exact ⟨hzl, by rw [← hl]; exact hz⟩
  simpa only [hfun] using
    openPartialHomeomorph_analytic_forward_deriv_ne_zero P hP z hzP

/-- Lattice translations have derivative one, so the covering-coordinate
derivative is constant on every literal projection fiber. -/
theorem chart_projection_deriv_eq_of_fiber
    (e : OpenPartialHomeomorph ComplexTorusCarrier ℂ)
    (he : e ∈ T.surface.charts) (z w : ℂ)
    (hz : T.projection z ∈ e.source) (hzw : T.projection z = T.projection w) :
    deriv (e ∘ T.projection) z = deriv (e ∘ T.projection) w := by
  let a := z - w
  have ha : a ∈ Submodule.span ℤ (Set.range b) := (T.fiber_iff z w).1 hzw
  have hp (u : ℂ) : T.projection (u + a) = T.projection u := by
    apply (T.fiber_iff (u + a) u).2
    convert ha using 1; ring
  have hfun : (e ∘ T.projection) ∘ (fun u : ℂ => u + a) =
      e ∘ T.projection := by
    funext u
    exact congrArg e (hp u)
  have hwa : w + a = z := by dsimp [a]; ring
  have hD : HasDerivAt (e ∘ T.projection)
      (deriv (e ∘ T.projection) z) (w + a) := by
    rw [hwa]
    exact (T.chart_projection_analytic e he z hz).differentiableAt.hasDerivAt
  have hcomp := hD.comp w ((hasDerivAt_id w).add_const a)
  simp only [id_eq] at hcomp
  rw [hfun, mul_one] at hcomp
  exact hcomp.deriv.symm

/-- The coefficient of the descended plane differential in each original chart;
it is zero off that chart's target. -/
def dzCoefficient : ComplexTorusCarrier → ℂ → ℂ :=
  letI := T.surface.toRiemannAtlas.toChartedSpace
  fun x => (chartAt ℂ x).target.indicator fun w =>
    (deriv ((chartAt ℂ x) ∘ T.projection)
      (Function.surjInv T.surjective ((chartAt ℂ x).symm w)))⁻¹

/-- The coefficient may be evaluated using any lift of the original point. -/
theorem dzCoefficient_apply (x : ComplexTorusCarrier) (z : ℂ) :
    letI := T.surface.toRiemannAtlas.toChartedSpace
    T.projection z ∈ (chartAt ℂ x).source →
    T.dzCoefficient x (chartAt ℂ x (T.projection z)) =
      (deriv ((chartAt ℂ x) ∘ T.projection) z)⁻¹ := by
  let := T.surface.toRiemannAtlas.toChartedSpace
  intro hz
  rw [dzCoefficient, indicator_of_mem ((chartAt ℂ x).map_source hz)]
  apply congrArg Inv.inv
  have hs : T.projection
      (Function.surjInv T.surjective
        ((chartAt ℂ x).symm (chartAt ℂ x (T.projection z)))) = T.projection z := by
    rw [(chartAt ℂ x).left_inv hz]
    exact Function.surjInv_eq T.surjective _
  exact T.chart_projection_deriv_eq_of_fiber (chartAt ℂ x) (chart_mem_atlas ℂ x)
    _ z (by rw [hs]; exact hz) hs

/-- The coefficients obey the literal `(1,0)` transition law in the given atlas. -/
theorem dzCoefficient_isDiffFamily :
    letI := T.surface.toRiemannAtlas.toChartedSpace
    LiZhongQC.IsDiffFamily 1 0 T.dzCoefficient := by
  let := T.surface.toRiemannAtlas.toChartedSpace
  refine ⟨?_, ?_⟩
  · intro x z hz
    change (chartAt ℂ x).target.indicator _ z = 0
    exact indicator_of_notMem hz _
  · intro x y w hw hwx
    obtain ⟨z, hpz⟩ := T.surjective ((chartAt ℂ y).symm w)
    have hzy : T.projection z ∈ (chartAt ℂ y).source := by
      rw [hpz]
      exact (chartAt ℂ y).map_target hw
    have hzx : T.projection z ∈ (chartAt ℂ x).source := by rwa [hpz]
    have hwy : chartAt ℂ y (T.projection z) = w := by
      rw [hpz, (chartAt ℂ y).right_inv hw]
    have hTw : LiZhongQC.chartTransition x y w = chartAt ℂ x (T.projection z) := by
      simp only [LiZhongQC.chartTransition, hpz]
    have htrans : DifferentiableAt ℂ (LiZhongQC.chartTransition x y) w :=
      (T.surface.compatible (chartAt ℂ y) (chart_mem_atlas ℂ y)
        (chartAt ℂ x) (chart_mem_atlas ℂ x) w ⟨hw, hwx⟩).differentiableAt
    have hy : HasDerivAt ((chartAt ℂ y) ∘ T.projection)
        (deriv ((chartAt ℂ y) ∘ T.projection) z) z :=
      (T.chart_projection_analytic (chartAt ℂ y) (chart_mem_atlas ℂ y) z hzy).differentiableAt.hasDerivAt
    have hev : ((chartAt ℂ x) ∘ T.projection) =ᶠ[𝓝 z]
        LiZhongQC.chartTransition x y ∘ ((chartAt ℂ y) ∘ T.projection) := by
      filter_upwards [T.covering.continuous.continuousAt.preimage_mem_nhds
        ((chartAt ℂ y).open_source.mem_nhds hzy)] with v hv
      change chartAt ℂ x (T.projection v) =
        chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y (T.projection v)))
      rw [(chartAt ℂ y).left_inv hv]
    have hder : deriv ((chartAt ℂ x) ∘ T.projection) z =
        deriv (LiZhongQC.chartTransition x y) w *
          deriv ((chartAt ℂ y) ∘ T.projection) z := by
      rw [hev.deriv_eq]
      have htrans' : HasDerivAt (LiZhongQC.chartTransition x y)
          (deriv (LiZhongQC.chartTransition x y) w)
          (((chartAt ℂ y) ∘ T.projection) z) := by
        simpa only [Function.comp_apply, hwy] using htrans.hasDerivAt
      exact (htrans'.comp z hy).deriv
    have hKy := T.dzCoefficient_apply y z hzy
    rw [hwy] at hKy
    rw [hKy, hTw, T.dzCoefficient_apply x z hzx]
    simp only [zpow_one, zpow_zero, mul_one]
    rw [hder]
    have hx0 := T.chart_projection_deriv_ne_zero (chartAt ℂ x)
      (chart_mem_atlas ℂ x) z hzx
    have hy0 := T.chart_projection_deriv_ne_zero (chartAt ℂ y)
      (chart_mem_atlas ℂ y) z hzy
    have ht0 : deriv (LiZhongQC.chartTransition x y) w ≠ 0 := by
      intro ht
      rw [hder, ht, zero_mul] at hx0
      exact hx0 rfl
    field_simp [ht0, hy0]

/-- The descended coefficients are holomorphic on each original chart target. -/
theorem dzCoefficient_differentiableOn (x : ComplexTorusCarrier) :
    letI := T.surface.toRiemannAtlas.toChartedSpace
    DifferentiableOn ℂ (T.dzCoefficient x) (chartAt ℂ x).target := by
  let := T.surface.toRiemannAtlas.toChartedSpace
  intro w hw
  obtain ⟨z, hpz⟩ := T.surjective ((chartAt ℂ x).symm w)
  have hzx : T.projection z ∈ (chartAt ℂ x).source := by
    rw [hpz]
    exact (chartAt ℂ x).map_target hw
  obtain ⟨l, hzl, hl⟩ := T.covering.isLocalHomeomorph z
  let L : ℂ → ℂ := l.symm ∘ (chartAt ℂ x).symm
  have hsL : (chartAt ℂ x).symm w ∈ l.target := by
    rw [← hpz, hl]
    exact l.map_source hzl
  have hLw : L w = z := by
    change l.symm ((chartAt ℂ x).symm w) = z
    rw [← hpz, hl, l.left_inv hzl]
  have hLc : ContinuousAt L w :=
    (l.continuousAt_symm hsL).comp ((chartAt ℂ x).continuousAt_symm hw)
  have hnear : ∀ᶠ v in 𝓝 w,
      v ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm v ∈ l.target := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds hw,
      ((chartAt ℂ x).continuousAt_symm hw).preimage_mem_nhds
        (l.open_target.mem_nhds hsL)] with v hv hvl
    exact ⟨hv, hvl⟩
  have hev : ∀ᶠ v in 𝓝 w,
      ((chartAt ℂ x) ∘ T.projection) (L v) = v ∧
        T.dzCoefficient x v =
          (deriv ((chartAt ℂ x) ∘ T.projection) (L v))⁻¹ := by
    filter_upwards [hnear] with v hv
    have hpL : T.projection (L v) = (chartAt ℂ x).symm v := by
      change T.projection (l.symm ((chartAt ℂ x).symm v)) = _
      rw [hl, l.right_inv hv.2]
    have hLx : T.projection (L v) ∈ (chartAt ℂ x).source := by
      rw [hpL]
      exact (chartAt ℂ x).map_target hv.1
    have hvL : chartAt ℂ x (T.projection (L v)) = v := by
      rw [hpL, (chartAt ℂ x).right_inv hv.1]
    refine ⟨hvL, ?_⟩
    have hcoeff := T.dzCoefficient_apply x (L v) hLx
    rw [hvL] at hcoeff
    exact hcoeff
  have hD := (T.chart_projection_analytic (chartAt ℂ x)
    (chart_mem_atlas ℂ x) z hzx).differentiableAt.hasDerivAt
  have hD0 := T.chart_projection_deriv_ne_zero (chartAt ℂ x)
    (chart_mem_atlas ℂ x) z hzx
  have hLd : HasDerivAt L (deriv ((chartAt ℂ x) ∘ T.projection) z)⁻¹ w :=
    HasDerivAt.of_local_left_inverse hLc (by simpa only [hLw] using hD) hD0
      (hev.mono fun _ h => h.1)
  have hdd : DifferentiableAt ℂ (deriv ((chartAt ℂ x) ∘ T.projection)) (L w) := by
    rw [hLw]
    exact (T.chart_projection_analytic (chartAt ℂ x)
      (chart_mem_atlas ℂ x) z hzx).deriv.differentiableAt
  have hdiff : DifferentiableAt ℂ
      (fun v => (deriv ((chartAt ℂ x) ∘ T.projection) (L v))⁻¹) w :=
    (hdd.comp w hLd.differentiableAt).inv
      (by simpa only [Function.comp_apply, hLw] using hD0)
  exact (hdiff.congr_of_eventuallyEq (hev.mono fun _ h => h.2)).differentiableWithinAt

/-- The plane differential pulls back literally to coefficient one at every
lifted point of each original chart domain. -/
theorem dzCoefficient_pullback (x : ComplexTorusCarrier) (z : ℂ) :
    letI := T.surface.toRiemannAtlas.toChartedSpace
    T.projection z ∈ (chartAt ℂ x).source →
    T.dzCoefficient x (chartAt ℂ x (T.projection z)) *
      deriv ((chartAt ℂ x) ∘ T.projection) z = 1 := by
  let := T.surface.toRiemannAtlas.toChartedSpace
  intro hz
  rw [T.dzCoefficient_apply x z hz]
  exact inv_mul_cancel₀
    (T.chart_projection_deriv_ne_zero (chartAt ℂ x) (chart_mem_atlas ℂ x) z hz)

end ComplexTorusModel

/-- The normalized torus has the original holomorphic differential descended
from `dz`, with the stated literal pullback through its normalized projection. -/
theorem normalizedTorusDzDescent (τ : ℍ) :
    letI := (normalizedTorusModel τ).surface.toRiemannAtlas.toChartedSpace
    ∃ η : ↥(LiZhongQC.diffFamilySubmodule ComplexTorusCarrier 1 0),
      (∀ x : ComplexTorusCarrier,
        DifferentiableOn ℂ (η.val x) (chartAt ℂ x).target) ∧
      ∀ (x : ComplexTorusCarrier) (z : ℂ),
        (normalizedTorusModel τ).projection z ∈ (chartAt ℂ x).source →
          η.val x ((chartAt ℂ x) ((normalizedTorusModel τ).projection z)) *
            deriv ((chartAt ℂ x) ∘ (normalizedTorusModel τ).projection) z = 1 := by
  let T := normalizedTorusModel τ
  let := T.surface.toRiemannAtlas.toChartedSpace
  refine ⟨⟨T.dzCoefficient, T.dzCoefficient_isDiffFamily⟩,
    T.dzCoefficient_differentiableOn, T.dzCoefficient_pullback⟩

end LowDimensionalTopology.Geometry.Surfaces
