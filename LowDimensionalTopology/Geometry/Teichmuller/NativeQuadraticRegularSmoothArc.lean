module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticPlanarGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticMinimumZeroTimes
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Smooth local arcs of the actual finite quadratic minimum

At a regular point, the existing planar straightening theorem identifies the
entire small subarc image with one segment in an analytic natural coordinate.
The inverse coordinate parametrizes that same image by a smooth embedded arc.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem quadratic_straight_image_segment
    {f : ℝ → ℂ} {s t : ℝ} (hst : s < t) (hc : ContinuousOn f (Icc s t))
    (hne : f s ≠ f t) {v : ℂ} (hv : v ≠ 0)
    (hinc : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, a ≤ b →
      ∃ r : ℝ, 0 ≤ r ∧ f b - f a = v * (r : ℂ)) :
    f '' Icc s t = segment ℝ (f s) (f t) := by
  let r : ℝ → ℝ := fun u => ((f u - f s) / v).re
  have hs : s ∈ Icc s t := left_mem_Icc.mpr hst.le
  have ht : t ∈ Icc s t := right_mem_Icc.mpr hst.le
  have hr (u : ℝ) (hu : u ∈ Icc s t) : f u = f s + v * (r u : ℂ) := by
    obtain ⟨a, _, ha⟩ := hinc s hs u hu hu.1
    have hra : r u = a := by
      dsimp only [r]
      rw [ha, mul_div_cancel_left₀ _ hv, Complex.ofReal_re]
    rw [hra]
    exact (sub_eq_iff_eq_add.mp ha).trans (add_comm _ _)
  have hrmono : MonotoneOn r (Icc s t) := by
    intro a ha b hb hab
    obtain ⟨c, hc0, hc⟩ := hinc a ha b hb hab
    have hd : r b - r a = c := by
      dsimp only [r]
      rw [← Complex.sub_re, ← sub_div, sub_sub_sub_cancel_right,
        hc, mul_div_cancel_left₀ _ hv, Complex.ofReal_re]
    linarith
  have hr0 : r s = 0 := by simp only [r, sub_self, zero_div, Complex.zero_re]
  have hrpos : 0 < r t := by
    have hnonneg : 0 ≤ r t := hr0 ▸ hrmono hs ht hst.le
    apply lt_of_le_of_ne hnonneg
    intro he
    apply hne
    rw [hr t ht, ← he, Complex.ofReal_zero, mul_zero, add_zero]
  have hrc : ContinuousOn r (Icc s t) :=
    Complex.continuous_re.comp_continuousOn ((hc.sub continuousOn_const).div_const v)
  have hform (u : ℝ) (hu : u ∈ Icc s t) :
      f s + (r u / r t) • (f t - f s) = f u := by
    rw [hr t ht, hr u hu, add_sub_cancel_left, Complex.real_smul,
      Complex.ofReal_div]
    have hrtne : (r t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    field_simp [hrtne]
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    rw [segment_eq_image']
    refine ⟨r u / r t, ⟨?_, ?_⟩, hform u hu⟩
    · exact div_nonneg (hr0 ▸ hrmono hs hu hu.1) hrpos.le
    · exact (div_le_one hrpos).mpr (hrmono hu ht hu.2)
  · intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    have htarget : a * r t ∈ Icc (r s) (r t) := by
      rw [hr0]
      exact ⟨mul_nonneg ha.1 hrpos.le, (mul_le_mul_of_nonneg_right ha.2 hrpos.le).trans_eq
        (one_mul _)⟩
    obtain ⟨u, hu, heu⟩ := intermediate_value_Icc hst.le hrc htarget
    refine ⟨u, hu, ?_⟩
    rw [← hform u hu, heu, mul_div_cancel_right₀ _ hrpos.ne']

/-- Every sufficiently small regular subarc of the supplied finite minimum
has an injective smooth parametrization of exactly the same original trace. -/
theorem native_quadratic_minimum_regular_smooth_arc
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (δ : Path a b),
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        NativePathHasNoPause δ →
        ∀ t₀ ∈ Icc (0 : ℝ) 1, ψ (δ.extend t₀ : ℂ) ≠ 0 →
        ∃ ε : ℝ, 0 < ε ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            t₀ - ε < s → s < t → t < t₀ + ε →
            ∃ c : ℝ → ℂ,
              ContDiffOn ℝ ∞ c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
              c 0 = (δ.extend s : ℂ) ∧ c 1 = (δ.extend t : ℂ) ∧
              c '' Icc 0 1 = (fun u : ℝ => (δ.extend u : ℂ)) '' Icc s t := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b δ hfinite hmin hclock t₀ ht₀ hreg
  have hinj := (native_quadratic_nonpausing_minimum_injective_zero_times
    R q hq hp δ hfinite hmin hclock).1
  have hgeo := native_finite_allPathMinimum_isPhiGeodesic R q hq hp δ hfinite hmin
  obtain ⟨β, hβ, hβgeo, hβclock⟩ := native_finite_localGeodesic_planar
    R.toRiemannSurface q hp δ hfinite hgeo hclock
  have hβreg : ψ (β.toFun t₀) ≠ 0 := by rw [hβ]; exact hreg
  obtain ⟨ε, hε, ζ, χ, W, v, hv, hWo, hWH, hζan, hζinj, hWimage,
      hχ, hnear, hstraight⟩ := s25g_local isOpen_upperHalf
        (utm_liftQD_differentiableOn q.property hp) hβgeo hβclock ht₀ hβreg
  refine ⟨ε, hε, ?_⟩
  intro s hs t ht hleft hst hright
  have hmem (u : ℝ) (hu : u ∈ Icc s t) : u ∈ Icc (0 : ℝ) 1 :=
    ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have hwin (u : ℝ) (hu : u ∈ Icc s t) : β.toFun u ∈ W :=
    hnear u (hmem u hu) (hleft.trans_le hu.1) (hu.2.trans_lt hright)
  have hβcont : Continuous β.toFun := by
    rw [hβ]
    exact UpperHalfPlane.continuous_coe.comp δ.continuous_extend
  have hζcont : ContinuousOn (fun u => ζ (β.toFun u)) (Icc s t) := by
    intro u hu
    exact ((hζan _ (hwin u hu)).1.continuousAt.comp
      hβcont.continuousAt).continuousWithinAt
  have hends : ζ (β.toFun s) ≠ ζ (β.toFun t) := by
    intro he
    have hvals := hζinj (hwin s (left_mem_Icc.mpr hst.le))
      (hwin t (right_mem_Icc.mpr hst.le)) he
    rw [hβ] at hvals
    have hpaths := UpperHalfPlane.coe_injective hvals
    rw [δ.extend_apply hs, δ.extend_apply ht] at hpaths
    have htime := congrArg (fun u : unitInterval => (u : ℝ)) (hinj hpaths)
    exact hst.ne htime
  have hvne : v ≠ 0 := by intro h; simp only [h, norm_zero, zero_ne_one] at hv
  have himage : (fun u => ζ (β.toFun u)) '' Icc s t =
      segment ℝ (ζ (β.toFun s)) (ζ (β.toFun t)) := by
    apply quadratic_straight_image_segment hst hζcont hends hvne
    intro u hu w hw huw
    exact ⟨(phiSegmentLength ψ β u w).toReal, ENNReal.toReal_nonneg,
      hstraight u (hmem u hu) w (hmem w hw) (hleft.trans_le hu.1) huw
        (hw.2.trans_lt hright)⟩
  let A : ℝ → ℂ := fun r => AffineMap.lineMap (ζ (β.toFun s)) (ζ (β.toFun t)) r
  have hA (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : A r ∈ ζ '' W := by
    have hrange : A r ∈ (fun u => ζ (β.toFun u)) '' Icc s t := by
      rw [himage]
      exact lineMap_mem_segment ℝ _ _ hr
    obtain ⟨u, hu, he⟩ := hrange
    exact ⟨β.toFun u, hwin u hu, he⟩
  have hχleft (u : ℝ) (hu : u ∈ Icc s t) : χ (ζ (β.toFun u)) = β.toFun u := by
    have hi := hχ (ζ (β.toFun u)) ⟨β.toFun u, hwin u hu, rfl⟩
    exact hζinj hi.1 (hwin u hu) hi.2.1
  have hχsm : ContDiffOn ℝ ∞ χ (ζ '' W) :=
    ((show DifferentiableOn ℂ χ (ζ '' W) from
      fun z hz => (hχ z hz).2.2.differentiableAt.differentiableWithinAt).contDiffOn
        hWimage).restrict_scalars ℝ
  have hAsm : ContDiff ℝ ∞ A := by
    dsimp only [A]
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  let c : ℝ → ℂ := χ ∘ A
  refine ⟨c, hχsm.comp hAsm.contDiffOn hA, ?_, ?_, ?_, ?_⟩
  · intro u hu w hw he
    have hea := congrArg ζ he
    change ζ (χ (A u)) = ζ (χ (A w)) at hea
    rw [(hχ _ (hA u hu)).2.1, (hχ _ (hA w hw)).2.1] at hea
    exact (AffineMap.lineMap_injective ℝ hends) hea
  · change χ (AffineMap.lineMap (ζ (β.toFun s)) (ζ (β.toFun t)) 0) = _
    rw [AffineMap.lineMap_apply_zero, hχleft s (left_mem_Icc.mpr hst.le), hβ]
  · change χ (AffineMap.lineMap (ζ (β.toFun s)) (ζ (β.toFun t)) 1) = _
    rw [AffineMap.lineMap_apply_one, hχleft t (right_mem_Icc.mpr hst.le), hβ]
  · rw [← hβ]
    apply Subset.antisymm
    · rintro z ⟨r, hr, rfl⟩
      have hAr : A r ∈ (fun u => ζ (β.toFun u)) '' Icc s t := by
        rw [himage]
        exact lineMap_mem_segment ℝ _ _ hr
      obtain ⟨u, hu, he⟩ := hAr
      refine ⟨u, hu, ?_⟩
      change β.toFun u = χ (A r)
      rw [← he, hχleft u hu]
    · rintro z ⟨u, hu, rfl⟩
      have hz : ζ (β.toFun u) ∈ segment ℝ (ζ (β.toFun s)) (ζ (β.toFun t)) := by
        rw [← himage]
        exact ⟨u, hu, rfl⟩
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨r, hr, he⟩ := hz
      refine ⟨r, hr, ?_⟩
      change χ (A r) = β.toFun u
      rw [show A r = ζ (β.toFun u) from he, hχleft u hu]

private theorem regularArc_native_chart (x : UpperHalfPlane) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    chartAt ℂ x = UpperHalfPlane.ofComplex.symm := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  have hx := chart_mem_atlas ℂ x
  change chartAt ℂ x ∈ ({UpperHalfPlane.ofComplex.symm} :
    Set (OpenPartialHomeomorph UpperHalfPlane ℂ)) at hx
  exact Set.mem_singleton_iff.mp hx

/-- If the interior of the actual finite non-pausing minimum contains no
zero, its original continuous arc is a quadratic segment. No smooth clock
is assumed in this geometric assertion. -/
theorem native_quadratic_minimum_isQuadraticSegment_of_zero_free
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (δ : Path a b),
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        NativePathHasNoPause δ →
        (∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → ψ (δ t : ℂ) ≠ 0) →
        IsQuadraticSegment upperHalfNativeSurface qH δ.toContinuousMap := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b δ hfinite hmin hclock hzero
  have hinj := (native_quadratic_nonpausing_minimum_injective_zero_times
    R q hq hp δ hfinite hmin hclock).1
  have hgeo := native_finite_allPathMinimum_isPhiGeodesic R q hq hp δ hfinite hmin
  obtain ⟨β, hβ, hβgeo, hβclock⟩ := native_finite_localGeodesic_planar
    R.toRiemannSurface q hp δ hfinite hgeo hclock
  have hβcont : Continuous β.toFun := by
    rw [hβ]
    exact UpperHalfPlane.continuous_coe.comp δ.continuous_extend
  refine ⟨hinj, ?_⟩
  intro t₀ ht₀0 ht₀1
  have hreg : ψ (β.toFun (t₀ : ℝ)) ≠ 0 := by
    simpa only [hβ, δ.extend_apply t₀.property] using hzero t₀ ht₀0 ht₀1
  obtain ⟨ε, hε, ζ, χ, W, v, hv, hWo, hWH, hζan, hζinj, hWimage,
      hχ, hnear, hstraight⟩ := s25g_local isOpen_upperHalf
        (utm_liftQD_differentiableOn q.property hp) hβgeo hβclock t₀.property hreg
  have hzW : β.toFun (t₀ : ℝ) ∈ W :=
    hnear (t₀ : ℝ) t₀.property (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)
  let f : ℂ → ℂ := fun z => ζ z - ζ (β.toFun (t₀ : ℝ))
  have hfa : AnalyticAt ℂ f (β.toFun (t₀ : ℝ)) :=
    (hζan _ hzW).1.sub analyticAt_const
  have hfd : deriv f (β.toFun (t₀ : ℝ)) ≠ 0 := by
    simpa only [f, deriv_sub_const] using (hζan _ hzW).2.2
  let H := hfa.hasStrictDerivAt.hasStrictFDerivAt_equiv hfd
  let e := (H.toOpenPartialHomeomorph f).restrOpen W hWo
  have hecoe : (e : ℂ → ℂ) = f := rfl
  have hzE : β.toFun (t₀ : ℝ) ∈ e.source :=
    ⟨H.mem_toOpenPartialHomeomorph_source, hzW⟩
  have hcenter : β.toFun (t₀ : ℝ) = (δ t₀ : ℂ) := by
    simp only [hβ, δ.extend_apply t₀.property]
  have hN : {u : ℝ | β.toFun u ∈ e.source} ∈ 𝓝 (t₀ : ℝ) :=
    hβcont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hzE)
  obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.mp hN
  let r : ℝ := min (min d ε) (min (t₀ : ℝ) (1 - (t₀ : ℝ))) / 2
  have hminpos : 0 < min (min d ε) (min (t₀ : ℝ) (1 - (t₀ : ℝ))) :=
    lt_min (lt_min hd hε) (lt_min ht₀0 (sub_pos.mpr ht₀1))
  have hr : 0 < r := half_pos hminpos
  have hrmin : r < min (min d ε) (min (t₀ : ℝ) (1 - (t₀ : ℝ))) :=
    half_lt_self hminpos
  have hrd : r < d := hrmin.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrε : r < ε := hrmin.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrt : r < (t₀ : ℝ) := hrmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr1 : r < 1 - (t₀ : ℝ) := hrmin.trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  let s : unitInterval := ⟨(t₀ : ℝ) - r, sub_nonneg.mpr hrt.le,
    (sub_le_self _ hr.le).trans t₀.property.2⟩
  let t : unitInterval := ⟨(t₀ : ℝ) + r, add_nonneg t₀.property.1 hr.le,
    by linarith only [hr1]⟩
  have hs₀ : s < t₀ := sub_lt_self _ hr
  have ht₀ : t₀ < t := lt_add_of_pos_right _ hr
  have hst : s < t := hs₀.trans ht₀
  have hmem (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) : u ∈ Icc (0 : ℝ) 1 :=
    ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩
  have hwin (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) :
      (t₀ : ℝ) - ε < u ∧ u < (t₀ : ℝ) + ε := by
    change (t₀ : ℝ) - r ≤ u ∧ u ≤ (t₀ : ℝ) + r at hu
    exact ⟨(sub_lt_sub_left hrε _).trans_le hu.1,
      by linarith only [hu.2, hrε]⟩
  have hE (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) : β.toFun u ∈ e.source := by
    apply hdsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change (t₀ : ℝ) - r ≤ u ∧ u ≤ (t₀ : ℝ) + r at hu
    constructor <;> linarith only [hu.1, hu.2, hrd]
  have hfc : ContinuousOn (fun u => f (β.toFun u)) (Icc (s : ℝ) (t : ℝ)) := by
    intro u hu
    exact (((hζan _ (hE u hu).2).1.sub analyticAt_const).continuousAt.comp
      hβcont.continuousAt).continuousWithinAt
  have hends : f (β.toFun (s : ℝ)) ≠ f (β.toFun (t : ℝ)) := by
    intro he
    have heζ : ζ (β.toFun (s : ℝ)) = ζ (β.toFun (t : ℝ)) := by
      simpa only [f, sub_left_inj] using he
    have hvals := hζinj (hE (s : ℝ) (left_mem_Icc.mpr hst.le)).2
      (hE (t : ℝ) (right_mem_Icc.mpr hst.le)).2 heζ
    simp only [hβ, δ.extend_apply s.property, δ.extend_apply t.property] at hvals
    exact hst.ne (hinj (UpperHalfPlane.coe_injective hvals))
  have hvne : v ≠ 0 := by intro h; simp only [h, norm_zero, zero_ne_one] at hv
  have himage : (fun u => f (β.toFun u)) '' Icc (s : ℝ) (t : ℝ) =
      segment ℝ (f (β.toFun (s : ℝ))) (f (β.toFun (t : ℝ))) := by
    apply quadratic_straight_image_segment hst hfc hends hvne
    intro u hu w hw huw
    refine ⟨(phiSegmentLength ψ β u w).toReal, ENNReal.toReal_nonneg, ?_⟩
    dsimp only [f]
    rw [sub_sub_sub_cancel_right]
    exact hstraight u (hmem u hu) w (hmem w hw) (hwin u hu).1 huw (hwin w hw).2
  rw [regularArc_native_chart (δ.toContinuousMap t₀)]
  refine ⟨?_, e, ?_, ?_, ?_, ?_, s, t, hs₀, ht₀, ?_, ?_⟩
  · change upperHalf.indicator ψ (δ t₀ : ℂ) ≠ 0
    rw [Set.indicator_of_mem (show (δ t₀ : ℂ) ∈ upperHalf from (δ t₀).im_pos)]
    exact hzero t₀ ht₀0 ht₀1
  · intro z hz
    change z ∈ (UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph
      UpperHalfPlane.coe).target
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, UpperHalfPlane.range_coe]
    exact hWH hz.2
  · intro z hz
    change AnalyticAt ℂ f z
    exact (hζan z hz.2).1.sub analyticAt_const
  · change f (δ t₀ : ℂ) = 0
    rw [← hcenter]
    exact sub_self _
  · intro z hz
    change deriv f z ^ 2 = upperHalf.indicator ψ z
    rw [Set.indicator_of_mem (hWH hz.2)]
    simpa only [f, deriv_sub_const] using (hζan z hz.2).2.1
  · intro u hu
    refine ⟨by trivial, ?_⟩
    change (δ u : ℂ) ∈ e.source
    simpa only [hβ, δ.extend_apply u.property] using hE (u : ℝ) hu
  · change (fun u : unitInterval => e (δ u : ℂ)) '' Icc s t =
      segment ℝ (e (δ s : ℂ)) (e (δ t : ℂ))
    have heimage : (fun u : unitInterval => e (δ u : ℂ)) '' Icc s t =
        (fun u : ℝ => f (β.toFun u)) '' Icc (s : ℝ) (t : ℝ) := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨(u : ℝ), hu, ?_⟩
        simp only [hβ, δ.extend_apply u.property, hecoe]
      · rintro ⟨u, hu, he⟩
        refine ⟨⟨u, hmem u hu⟩, hu, ?_⟩
        rw [← he]
        simp only [hβ, δ.extend_apply (hmem u hu), hecoe]
    rw [heimage, himage]
    simp only [hβ, δ.extend_apply s.property, δ.extend_apply t.property, hecoe]

end LowDimensionalTopology.Geometry.Teichmuller
