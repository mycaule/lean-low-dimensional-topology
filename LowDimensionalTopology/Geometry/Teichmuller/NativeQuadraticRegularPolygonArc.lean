/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticRegularSmoothArc
public import LowDimensionalTopology.Geometry.Teichmuller.RegularQuadraticInverseArc

/-! Strengthen the actual regular minimum-arc construction with its original
quadratic phase and nonzero one-sided endpoint derivatives. The segment-image
and inverse-coordinate construction extend NativeQuadraticRegularSmoothArc. -/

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
theorem native_quadratic_minimum_regular_polygon_arc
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
              (∀ u ∈ Icc (0 : ℝ) 1, derivWithin c (Icc 0 1) u ≠ 0) ∧
              IsPhiStraightArc ψ c 0 1 ∧ c 0 = (δ.extend s : ℂ) ∧ c 1 = (δ.extend t : ℂ) ∧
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
  let c : ℝ → ℂ := χ ∘ A
  have hsegment : segment ℝ (ζ (β.toFun s)) (ζ (β.toFun t)) ⊆ ζ '' W := by
    intro z hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact hA u hu
  have hregular : ContDiffOn ℝ ∞ c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, derivWithin c (Icc 0 1) u ≠ 0) ∧
      IsPhiStraightArc ψ c 0 1 :=
    inverseNaturalCoordinate_affine_regular_arc hWimage
      (fun z hz => (hζan z hz).2) hχ hends hsegment
  refine ⟨c, hregular.1, hregular.2.1, hregular.2.2.1, hregular.2.2.2, ?_, ?_, ?_⟩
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

end LowDimensionalTopology.Geometry.Teichmuller
