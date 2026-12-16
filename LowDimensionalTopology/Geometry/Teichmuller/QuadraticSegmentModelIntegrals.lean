module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegments
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticUpperHalfDistance
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.UniformizedUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.NativeLiftedQuadraticIntervalLength
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticProjectionDistance
public import Mathlib.Topology.Order.IntermediateValue

/-! # Model integrals for quadratic geodesic segments -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal ContDiff Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem native_chartAt (x : UpperHalfPlane) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    chartAt ℂ x = UpperHalfPlane.ofComplex.symm := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  have hx := chart_mem_atlas ℂ x
  change chartAt ℂ x ∈ ({UpperHalfPlane.ofComplex.symm} :
    Set (OpenPartialHomeomorph UpperHalfPlane ℂ)) at hx
  exact Set.mem_singleton_iff.mp hx

private theorem native_chartAt_fun (x : UpperHalfPlane) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    (chartAt ℂ x : UpperHalfPlane → ℂ) = UpperHalfPlane.coe := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  rw [native_chartAt x]
  rfl

private theorem native_lengthOn_eq_model_integral
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (z₀ : UpperHalfPlane) (m : ℕ) (ξ : ℂ → ℂ) (r : ℝ), 0 < r →
        closedBall (z₀ : ℂ) r ⊆ upperHalf →
        (∀ z ∈ closedBall (z₀ : ℂ) r, AnalyticAt ℂ ξ z ∧ deriv ξ z ≠ 0 ∧
          ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) →
        InjOn ξ (closedBall (z₀ : ℂ) r) →
        ∀ {a b : UpperHalfPlane} (L : Path a b) (s t : ℝ),
          0 ≤ s → s < t → t ≤ 1 →
          (∃ K : NNReal, LipschitzOnWith K (fun u : ℝ => (L.extend u : ℂ)) (Icc s t)) →
          (∀ u ∈ Icc s t, (L.extend u : ℂ) ∈ ball (z₀ : ℂ) r) →
          phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) L s t =
            ∫⁻ u in Ioo s t,
              phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)
                (ξ (L.extend u : ℂ)) *
              ‖deriv (fun v : ℝ => ξ (L.extend v : ℂ)) u‖ₑ := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro z₀ m ξ r hr hball han hinj a b L s t hs hst ht hLip hsrc
  have hchart := native_chartAt z₀
  have hcenter : chartAt ℂ z₀ z₀ = (z₀ : ℂ) := by rw [hchart]; rfl
  have han' : ∀ z ∈ closedBall (chartAt ℂ z₀ z₀) r,
      AnalyticAt ℂ ξ z ∧ deriv ξ z ≠ 0 ∧
        (qH : UpperHalfPlane → ℂ → ℂ) z₀ z =
          (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2 := by
    intro z hz
    rw [hcenter] at hz
    obtain ⟨hξ, hdξ, hψ⟩ := han z hz
    refine ⟨hξ, hdξ, ?_⟩
    change upperHalf.indicator ψ z = _
    rw [Set.indicator_of_mem (hball hz)]
    exact hψ
  have hinj' : InjOn ξ (closedBall (chartAt ℂ z₀ z₀) r) := by
    simpa only [hcenter] using hinj
  rw [liftedQuadraticLengthOn_eq_integral_of_lipschitz R.toRiemannSurface q hp
    a b L s t hs hst ht hLip]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hx : L.extend u ∈ (chartAt ℂ z₀).source := by
    rw [hchart]
    change L.extend u ∈ (univ : Set UpperHalfPlane)
    trivial
  have hξ := s25e_pw qH.property z₀ m ξ hr han' hinj'
    (γ := L.extend) L.continuous_extend.continuousAt hx (by
      rw [hchart]
      exact hsrc u (Ioo_subset_Icc_self hu))
  rw [native_chartAt_fun z₀] at hξ
  change phiDensity ((qH : UpperHalfPlane → ℂ → ℂ) z₀) (L.extend u : ℂ) *
      ‖deriv (fun v : ℝ => (L.extend v : ℂ)) u‖ₑ = _ at hξ
  have hcoef : (qH : UpperHalfPlane → ℂ → ℂ) z₀ (L.extend u : ℂ) = ψ (L.extend u : ℂ) := by
    change upperHalf.indicator ψ (L.extend u : ℂ) = ψ (L.extend u : ℂ)
    have hz : (L.extend u : ℂ) ∈ upperHalf := (L.extend u).im_pos
    exact Set.indicator_of_mem hz ψ
  simpa only [phiDensity, hcoef] using hξ

private theorem model_ray_integral_of_monotone_clock
    (m : ℕ) (hm : 0 < m) {f : ℝ → ℂ} {s t : ℝ} (hst : s < t)
    {K : NNReal} (hf : LipschitzOnWith K f (Icc s t))
    (ρ : ℝ → ℝ) (hρc : ContinuousOn ρ (Icc s t))
    (hρm : MonotoneOn ρ (Icc s t)) (d : ℝ)
    (hρ0 : ∀ u ∈ Icc s t, 0 ≤ d * ρ u)
    (v : ℂ) (hv : ‖v‖ = 1)
    (hline : ∀ u ∈ Icc s t, f u = ((d * ρ u : ℝ) : ℂ) * v) :
    ∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (f u) *
        ‖deriv f u‖ₑ =
      ENNReal.ofReal (|(d * ρ t) ^ (((m : ℝ) + 2) / 2) -
        (d * ρ s) ^ (((m : ℝ) + 2) / 2)|) := by
  let c : ℝ := ((m : ℝ) + 2) / 2
  have hc : 1 < c := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [c]
    linarith
  let F : ℝ → ℂ := fun u => ((d * u : ℝ) : ℂ) * v
  let σ : ℝ → ℝ := fun u => ρ (projIcc s t hst.le u)
  have hσm : Monotone σ := fun u w huw =>
    hρm (projIcc s t hst.le u).property (projIcc s t hst.le w).property
      (monotone_projIcc hst.le huw)
  have hσc : Continuous σ := hρc.domRestrict.comp continuous_projIcc
  have hσs : σ s = ρ s := by
    dsimp only [σ]
    rw [projIcc_of_mem hst.le (left_mem_Icc.mpr hst.le)]
  have hσt : σ t = ρ t := by
    dsimp only [σ]
    rw [projIcc_of_mem hst.le (right_mem_Icc.mpr hst.le)]
  have hFLip : LipschitzWith ‖(d : ℂ) * v‖₊ F := by
    refine LipschitzWith.of_dist_le_mul fun u w => ?_
    dsimp only [F]
    rw [dist_eq_norm, show ((d * u : ℝ) : ℂ) * v - ((d * w : ℝ) : ℂ) * v =
      ((u - w : ℝ) : ℂ) * ((d : ℂ) * v) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
    exact le_of_eq (mul_comm _ _)
  have hF : AbsolutelyContinuousOnInterval F (σ s) (σ t) :=
    hFLip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hEq : EqOn f (F ∘ σ) (uIcc s t) := by
    rw [uIcc_of_le hst.le]
    intro u hu
    dsimp only [Function.comp_def, F, σ]
    rw [projIcc_of_mem hst.le hu]
    exact hline u hu
  have hfAC : AbsolutelyContinuousOnInterval f s t :=
    (show LipschitzOnWith K f (uIcc s t) by
      simpa only [uIcc_of_le hst.le] using hf).absolutelyContinuousOnInterval
  have hG : AbsolutelyContinuousOnInterval (F ∘ σ) s t := hfAC.congr hEq
  let g : ℝ → ENNReal := fun u =>
    phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (F u)
  have hg : Measurable g := by
    have hcont : Continuous g := by
      dsimp only [g, phiDensity]
      exact ENNReal.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (by fun_prop))
    exact hcont.measurable
  have hweighted := s26v_b_reparam_lintegral hst.le hσm hσc hF hG hg
  rw [hσs, hσt] at hweighted
  have hrst : ρ s ≤ ρ t :=
    hρm (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst.le
  have hclock : ρ '' Icc s t = Icc (ρ s) (ρ t) := by
    refine subset_antisymm ?_ (intermediate_value_Icc hst.le hρc)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hρm (left_mem_Icc.mpr hst.le) hu hu.1,
      hρm hu (right_mem_Icc.mpr hst.le) hu.2⟩
  have hrad := s25e_radial_len (v := v) (α := 0) (β := d) hc hrst
    (fun u hu => by
      obtain ⟨w, hw, rfl⟩ := hclock.symm ▸ hu
      simpa only [zero_add] using hρ0 w hw)
  calc
    _ = ∫⁻ u in Ioo s t, g (σ u) * ‖deriv (F ∘ σ) u‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hev : f =ᶠ[𝓝 u] F ∘ σ := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
        exact hEq (by simpa only [uIcc_of_le hst.le] using Ioo_subset_Icc_self hw)
      change _ =
        phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) ((F ∘ σ) u) *
          ‖deriv (F ∘ σ) u‖ₑ
      rw [← hEq (by simpa only [uIcc_of_le hst.le] using Ioo_subset_Icc_self hu),
        ← hev.deriv_eq]
    _ = ∫⁻ u in Ioo (ρ s) (ρ t), g u * ‖deriv F u‖ₑ := hweighted
    _ = _ := by
      dsimp only [g]
      simp only [phiDensity, s25e_rho_eq]
      simpa only [F, c, zero_add, hv, Real.one_rpow, one_mul] using hrad

private theorem model_radial_increment_le_dist (m : ℕ) (a b : ℂ) :
    ENNReal.ofReal (|‖b‖ ^ (((m : ℝ) + 2) / 2) - ‖a‖ ^ (((m : ℝ) + 2) / 2)|) ≤
      metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)) a b := by
  let G : ℂ → ℝ := fun w =>
    |‖w‖ ^ (((m : ℝ) + 2) / 2) - ‖a‖ ^ (((m : ℝ) + 2) / 2)|
  have hG : ∀ x : ℂ, ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ y : ℂ, ‖y - x‖ < δ →
      |G y - G x| ≤ ((((m : ℝ) + 2) / 2) *
        ‖x‖ ^ ((((m : ℝ) + 2) / 2) - 1) + ε) * ‖y - x‖ := by
    intro x ε hε
    obtain ⟨δ, hδ, hδbound⟩ := s25e_radial_hG m x ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    calc |G y - G x| ≤
          |(‖y‖ ^ (((m : ℝ) + 2) / 2) - ‖a‖ ^ (((m : ℝ) + 2) / 2)) -
            (‖x‖ ^ (((m : ℝ) + 2) / 2) - ‖a‖ ^ (((m : ℝ) + 2) / 2))| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = |‖y‖ ^ (((m : ℝ) + 2) / 2) - ‖x‖ ^ (((m : ℝ) + 2) / 2)| := by
          congr 1
          ring
      _ ≤ _ := hδbound y hy
  unfold metricDist
  refine le_iInf₂ fun γ hγ => ?_
  change ENNReal.ofReal (G b) ≤
    phiLength (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) γ
  exact s25e_cone_lower m hG (by simp only [G, sub_self, abs_zero]) hγ

private theorem model_flat_chord_le_dist (a b : ℂ) :
    ENNReal.ofReal ‖b - a‖ ≤
      metricDist univ (phiDensity (fun w : ℂ => (((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * w ^ 0)) a b := by
  let G : ℂ → ℝ := fun w => ‖w - a‖
  have hG : ∀ x : ℂ, ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ y : ℂ, ‖y - x‖ < δ →
      |G y - G x| ≤ ((((0 : ℕ) + 2 : ℝ) / 2) *
        ‖x‖ ^ ((((0 : ℕ) + 2 : ℝ) / 2) - 1) + ε) * ‖y - x‖ := by
    intro x ε hε
    refine ⟨1, one_pos, fun y _ => ?_⟩
    have hnorm : |‖y - a‖ - ‖x - a‖| ≤ ‖y - x‖ := by
      simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y - a) (x - a)
    have hc : (((0 : ℕ) + 2 : ℝ) / 2) = 1 := by norm_num
    rw [hc]
    simp only [sub_self, Real.rpow_zero, one_mul]
    dsimp only [G]
    nlinarith [norm_nonneg (y - x)]
  unfold metricDist
  refine le_iInf₂ fun γ hγ => ?_
  change ENNReal.ofReal (G b) ≤
    phiLength (fun w : ℂ => (((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * w ^ 0) γ
  exact s25e_cone_lower 0 hG (by simp only [G, sub_self, norm_zero]) hγ

private theorem flat_line_integral_of_monotone_clock
    {f : ℝ → ℂ} {s t : ℝ} (hst : s < t) {K : NNReal}
    (hf : LipschitzOnWith K f (Icc s t)) (ρ : ℝ → ℝ)
    (hρc : ContinuousOn ρ (Icc s t)) (hρm : MonotoneOn ρ (Icc s t))
    (A v : ℂ) (hline : ∀ u ∈ Icc s t, f u = A + (ρ u : ℂ) * v) :
    ∫⁻ u in Ioo s t, ‖deriv f u‖ₑ = ENNReal.ofReal ‖f t - f s‖ := by
  let F : ℝ → ℂ := fun u => A + (u : ℂ) * v
  let σ : ℝ → ℝ := fun u => ρ (projIcc s t hst.le u)
  have hσm : Monotone σ := fun u w huw =>
    hρm (projIcc s t hst.le u).property (projIcc s t hst.le w).property
      (monotone_projIcc hst.le huw)
  have hσc : Continuous σ := hρc.domRestrict.comp continuous_projIcc
  have hσs : σ s = ρ s := by
    dsimp only [σ]
    rw [projIcc_of_mem hst.le (left_mem_Icc.mpr hst.le)]
  have hσt : σ t = ρ t := by
    dsimp only [σ]
    rw [projIcc_of_mem hst.le (right_mem_Icc.mpr hst.le)]
  have hFLip : LipschitzWith ‖v‖₊ F := by
    refine LipschitzWith.of_dist_le_mul fun u w => ?_
    dsimp only [F]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_mul,
      ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
    exact le_of_eq (mul_comm _ _)
  have hF : AbsolutelyContinuousOnInterval F (σ s) (σ t) :=
    hFLip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hEq : EqOn f (F ∘ σ) (uIcc s t) := by
    rw [uIcc_of_le hst.le]
    intro u hu
    dsimp only [Function.comp_def, F, σ]
    rw [projIcc_of_mem hst.le hu]
    exact hline u hu
  have hfAC : AbsolutelyContinuousOnInterval f s t :=
    (show LipschitzOnWith K f (uIcc s t) by
      simpa only [uIcc_of_le hst.le] using hf).absolutelyContinuousOnInterval
  have hG : AbsolutelyContinuousOnInterval (F ∘ σ) s t := hfAC.congr hEq
  have hweighted := s26v_b_reparam_lintegral (g := fun _ => 1)
    hst.le hσm hσc hF hG measurable_const
  simp only [one_mul] at hweighted
  rw [hσs, hσt] at hweighted
  have hrst : ρ s ≤ ρ t :=
    hρm (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst.le
  have hnorm : ‖f t - f s‖ = (ρ t - ρ s) * ‖v‖ := by
    rw [hline t (right_mem_Icc.mpr hst.le), hline s (left_mem_Icc.mpr hst.le),
      add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hrst)]
  calc
    _ = ∫⁻ u in Ioo s t, ‖deriv (F ∘ σ) u‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hev : f =ᶠ[𝓝 u] F ∘ σ := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
        exact hEq (by simpa only [uIcc_of_le hst.le] using Ioo_subset_Icc_self hw)
      rw [hev.deriv_eq]
    _ = ∫⁻ u in Ioo (ρ s) (ρ t), ‖deriv F u‖ₑ := hweighted
    _ = ENNReal.ofReal ((ρ t - ρ s) * ‖v‖) := by
      have hderiv (u : ℝ) : deriv F u = v :=
        ((hasDerivAt_ofReal_mul v u).const_add A).deriv
      simp only [hderiv, setLIntegral_const, Real.volume_Ioo]
      rw [← ofReal_norm, mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr hrst)]
    _ = _ := by rw [hnorm]

private theorem model_ray_cost_le_distance_of_clock
    (m : ℕ) (hm : 0 < m) {f : ℝ → ℂ} {s t : ℝ} (hst : s < t)
    {K : NNReal} (hf : LipschitzOnWith K f (Icc s t))
    (ρ : ℝ → ℝ) (hρc : ContinuousOn ρ (Icc s t))
    (hρm : MonotoneOn ρ (Icc s t)) (d : ℝ)
    (hρ0 : ∀ u ∈ Icc s t, 0 ≤ d * ρ u)
    (v : ℂ) (hv : ‖v‖ = 1)
    (hline : ∀ u ∈ Icc s t, f u = ((d * ρ u : ℝ) : ℂ) * v) :
    ∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (f u) *
        ‖deriv f u‖ₑ ≤
      metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
        (f s) (f t) := by
  rw [model_ray_integral_of_monotone_clock m hm hst hf ρ hρc hρm d hρ0 v hv hline]
  have hnorm (u : ℝ) (hu : u ∈ Icc s t) : ‖f u‖ = d * ρ u := by
    rw [hline u hu, norm_mul, hv, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hρ0 u hu)]
  rw [← hnorm s (left_mem_Icc.mpr hst.le), ← hnorm t (right_mem_Icc.mpr hst.le)]
  exact model_radial_increment_le_dist m (f s) (f t)

private theorem model_flat_cost_le_distance_of_clock
    {f : ℝ → ℂ} {s t : ℝ} (hst : s < t) {K : NNReal}
    (hf : LipschitzOnWith K f (Icc s t)) (ρ : ℝ → ℝ)
    (hρc : ContinuousOn ρ (Icc s t)) (hρm : MonotoneOn ρ (Icc s t))
    (A v : ℂ) (hline : ∀ u ∈ Icc s t, f u = A + (ρ u : ℂ) * v) :
    ∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * w ^ 0) (f u) *
        ‖deriv f u‖ₑ ≤
      metricDist univ (phiDensity (fun w : ℂ => (((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * w ^ 0))
        (f s) (f t) := by
  have hφ (z : ℂ) :
      phiDensity (fun w : ℂ => (((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * w ^ 0) z = 1 := by
    norm_num [phiDensity]
  calc
    _ = ∫⁻ u in Ioo s t, ‖deriv f u‖ₑ := by simp only [hφ, one_mul]
    _ = ENNReal.ofReal ‖f t - f s‖ :=
      flat_line_integral_of_monotone_clock hst hf ρ hρc hρm A v hline
    _ ≤ _ := model_flat_chord_le_dist (f s) (f t)

private theorem clock_of_injective_ray_image
    {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) {K : NNReal}
    (hf : LipschitzOnWith K f (Icc a b)) (hi : InjOn f (Icc a b))
    (v : ℂ) (hv : ‖v‖ = 1)
    (himage : ∀ u ∈ Icc a b, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * v) :
    ∃ (ρ : ℝ → ℝ) (d : ℝ), ContinuousOn ρ (Icc a b) ∧ MonotoneOn ρ (Icc a b) ∧
      (∀ u ∈ Icc a b, 0 ≤ d * ρ u) ∧
      ∀ u ∈ Icc a b, f u = ((d * ρ u : ℝ) : ℂ) * v := by
  have hvne : v ≠ 0 := by
    intro hzero
    have hbad : (0 : ℝ) = 1 := by simpa only [hzero, norm_zero] using hv
    exact zero_ne_one hbad
  let r : ℝ → ℝ := fun u => (f u / v).re
  have hr : ∀ u ∈ Icc a b, 0 ≤ r u ∧ f u = (r u : ℂ) * v := by
    intro u hu
    obtain ⟨r₀, hr₀, hfu⟩ := himage u hu
    have hdiv : f u / v = (r₀ : ℂ) := by rw [hfu, mul_div_cancel_right₀ _ hvne]
    have hval : r u = r₀ := by dsimp only [r]; rw [hdiv, Complex.ofReal_re]
    exact ⟨hval.symm ▸ hr₀, hval.symm ▸ hfu⟩
  have hrc : ContinuousOn r (Icc a b) :=
    Complex.continuous_re.comp_continuousOn (hf.continuousOn.div_const v)
  have hri : InjOn r (Icc a b) := by
    intro u hu w hw heq
    apply hi hu hw
    rw [(hr u hu).2, (hr w hw).2, heq]
  rcases hrc.strictMonoOn_of_injOn_Icc' hab hri with hmono | hanti
  · refine ⟨r, 1, hrc, hmono.monotoneOn, ?_, ?_⟩
    · intro u hu
      simpa only [one_mul] using (hr u hu).1
    · intro u hu
      simpa only [one_mul] using (hr u hu).2
  · refine ⟨-r, -1, hrc.neg, ?_, ?_, ?_⟩
    · intro u hu w hw huw
      exact neg_le_neg (hanti.antitoneOn hu hw huw)
    · intro u hu
      simpa only [Pi.neg_apply, neg_one_mul, neg_neg] using (hr u hu).1
    · intro u hu
      simpa only [Pi.neg_apply, neg_one_mul, neg_neg] using (hr u hu).2

private theorem clock_of_injective_segment_image
    {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) {K : NNReal}
    (hf : LipschitzOnWith K f (Icc a b)) (hi : InjOn f (Icc a b))
    (A B : ℂ) (hAB : A ≠ B)
    (himage : ∀ u ∈ Icc a b, f u ∈ segment ℝ A B) :
    ∃ (ρ : ℝ → ℝ) (v : ℂ), ContinuousOn ρ (Icc a b) ∧ MonotoneOn ρ (Icc a b) ∧
      ∀ u ∈ Icc a b, f u = A + (ρ u : ℂ) * v := by
  let v : ℂ := B - A
  have hv : v ≠ 0 := sub_ne_zero.mpr hAB.symm
  let ρ : ℝ → ℝ := fun u => ((f u - A) / v).re
  have hfact : ∀ u ∈ Icc a b, f u = A + (ρ u : ℂ) * v := by
    intro u hu
    obtain ⟨r₀, s₀, _, _, hrs, hfu⟩ := himage u hu
    have hreal : r₀ = 1 - s₀ := by linarith
    have hfu' : f u = A + (s₀ : ℂ) * v := by
      rw [← hfu, hreal]
      dsimp only [v]
      simp only [Complex.real_smul]
      push_cast
      ring
    have hval : ρ u = s₀ := by
      dsimp only [ρ]
      rw [hfu', add_sub_cancel_left, mul_div_cancel_right₀ _ hv, Complex.ofReal_re]
    exact hval.symm ▸ hfu'
  have hρc : ContinuousOn ρ (Icc a b) :=
    Complex.continuous_re.comp_continuousOn
      ((hf.continuousOn.sub continuousOn_const).div_const v)
  have hρi : InjOn ρ (Icc a b) := by
    intro u hu w hw heq
    apply hi hu hw
    rw [hfact u hu, hfact w hw, heq]
  rcases hρc.strictMonoOn_of_injOn_Icc' hab hρi with hmono | hanti
  · exact ⟨ρ, v, hρc, hmono.monotoneOn, hfact⟩
  · refine ⟨-ρ, -v, hρc.neg, ?_, ?_⟩
    · intro u hu w hw huw
      exact neg_le_neg (hanti.antitoneOn hu hw huw)
    · intro u hu
      simpa only [Pi.neg_apply, Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]
        using hfact u hu

private theorem native_lifted_coefficient_ne_zero
    {X : Type*} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      (upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp) : UpperHalfPlane → ℂ → ℂ) ≠ 0 := by
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  have hqne : (q : X → ℂ → ℂ) ≠ 0 := fun hzero => hq (Subtype.ext hzero)
  obtain ⟨z, hz, hψz⟩ := utm_liftQD_ne q.property hqne hp
  intro hzero
  have heq := congrFun (congrFun hzero ⟨z, hz⟩) z
  change upperHalf.indicator (utm_liftQD (q : X → ℂ → ℂ) p) z = 0 at heq
  rw [Set.indicator_of_mem hz] at heq
  exact hψz heq

private theorem native_model_neighborhood
    {X : Type*} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (z₀ : UpperHalfPlane) (m : ℕ) (ξ : ℂ → ℂ),
        AnalyticAt ℂ ξ (z₀ : ℂ) → ξ (z₀ : ℂ) = 0 → deriv ξ (z₀ : ℂ) ≠ 0 →
        (∀ᶠ z in 𝓝 (z₀ : ℂ),
          ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) →
        ∃ (r : ℝ) (W : Set UpperHalfPlane), 0 < r ∧ W ∈ 𝓝 z₀ ∧
          closedBall (z₀ : ℂ) r ⊆ upperHalf ∧
          (∀ z ∈ closedBall (z₀ : ℂ) r, AnalyticAt ℂ ξ z ∧ deriv ξ z ≠ 0 ∧
            ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) ∧
          InjOn ξ (closedBall (z₀ : ℂ) r) ∧
          ∀ a ∈ W, ∀ b ∈ W, ∀ δ : Path a b,
            metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
              (ξ (a : ℂ)) (ξ (b : ℂ)) ≤ phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.t2Space
  let := upperHalfNativeSurface.connectedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro z₀ m ξ hξ hξ0 hξd hξq
  have hchart := native_chartAt z₀
  have hcenter : chartAt ℂ z₀ z₀ = (z₀ : ℂ) := by rw [hchart]; rfl
  have htarget : (chartAt ℂ z₀).target = upperHalf := by
    rw [hchart]
    change (UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph
      UpperHalfPlane.coe).target = _
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, UpperHalfPlane.range_coe]
    rfl
  have hξ' : AnalyticAt ℂ ξ (chartAt ℂ z₀ z₀) := by simpa only [hcenter] using hξ
  have hξ0' : ξ (chartAt ℂ z₀ z₀) = 0 := by simpa only [hcenter] using hξ0
  have hξd' : deriv ξ (chartAt ℂ z₀ z₀) ≠ 0 := by simpa only [hcenter] using hξd
  have hξq' : ∀ᶠ z in 𝓝 (chartAt ℂ z₀ z₀),
      (qH : UpperHalfPlane → ℂ → ℂ) z₀ z =
        (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2 := by
    rw [hcenter]
    filter_upwards [hξq, isOpen_upperHalf.mem_nhds z₀.im_pos] with z hz hzH
    change upperHalf.indicator ψ z = _
    rw [Set.indicator_of_mem hzH]
    exact hz
  obtain ⟨r, hr, hsub, han, hinj⟩ :=
    s25e_local_chart qH.property z₀ m ξ hξ' hξ0' hξd' hξq'
  have hne := native_lifted_coefficient_ne_zero R q hq hp
  obtain ⟨W, hW, hlower⟩ :=
    s25e_surface_lower qH.property hne z₀ m ξ hξ' hξ0' hξd' hξq'
  have hsub' : closedBall (z₀ : ℂ) r ⊆ upperHalf := by
    simpa only [hcenter, htarget] using hsub
  refine ⟨r, W, hr, hW, hsub', ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨ha, hd, heq⟩ := han z (by simpa only [hcenter] using hz)
    refine ⟨ha, hd, ?_⟩
    change upperHalf.indicator ψ z = _ at heq
    rwa [Set.indicator_of_mem (hsub' hz)] at heq
  · simpa only [hcenter] using hinj
  · intro a ha b hb δ
    have h := hlower a ha b hb δ
    simpa only [native_chartAt_fun z₀] using h

private theorem model_cost_le_distance_of_ray_image
    (m : ℕ) {f : ℝ → ℂ} {s t : ℝ} (hst : s < t) {K : NNReal}
    (hf : LipschitzOnWith K f (Icc s t)) (hi : InjOn f (Icc s t))
    (v : ℂ) (hv : ‖v‖ = 1)
    (himage : ∀ u ∈ Icc s t, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * v) :
    ∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (f u) *
        ‖deriv f u‖ₑ ≤
      metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
        (f s) (f t) := by
  obtain ⟨ρ, d, hρc, hρm, hρ0, hline⟩ :=
    clock_of_injective_ray_image hst.le hf hi v hv himage
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    apply model_flat_cost_le_distance_of_clock hst hf ρ hρc hρm 0 ((d : ℂ) * v)
    intro u hu
    rw [hline u hu]
    push_cast
    ring
  · exact model_ray_cost_le_distance_of_clock m hm hst hf ρ hρc hρm d hρ0 v hv hline

private theorem model_flat_cost_le_distance_of_segment_image
    {f : ℝ → ℂ} {s t : ℝ} (hst : s < t) {K : NNReal}
    (hf : LipschitzOnWith K f (Icc s t)) (hi : InjOn f (Icc s t))
    (A B : ℂ) (hAB : A ≠ B)
    (himage : ∀ u ∈ Icc s t, f u ∈ segment ℝ A B) :
    ∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * w ^ 0) (f u) *
        ‖deriv f u‖ₑ ≤
      metricDist univ (phiDensity (fun w : ℂ => (((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * w ^ 0))
        (f s) (f t) := by
  obtain ⟨ρ, v, hρc, hρm, hline⟩ :=
    clock_of_injective_segment_image hst.le hf hi A B hAB himage
  exact model_flat_cost_le_distance_of_clock hst hf ρ hρc hρm A v hline

/-- The same injective Lipschitz ray parameter has its exact radial
increment as weighted length. Its own Lipschitz bound supplies the AC data. -/
theorem model_ray_integral_eq_radial_increment_of_rayImage
    (m : ℕ) (hm : 0 < m) {f : ℝ → ℂ} {s t : ℝ} (hst : s < t)
    {K : NNReal} (hf : LipschitzOnWith K f (Icc s t))
    (hi : InjOn f (Icc s t)) (v : ℂ) (hv : ‖v‖ = 1)
    (himage : ∀ u ∈ Icc s t, ∃ r : ℝ, 0 ≤ r ∧ f u = (r : ℂ) * v) :
    (∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (f u) *
        ‖deriv f u‖ₑ) =
      ENNReal.ofReal (|‖f t‖ ^ (((m : ℝ) + 2) / 2) -
        ‖f s‖ ^ (((m : ℝ) + 2) / 2)|) := by
  obtain ⟨ρ, d, hρc, hρm, hρ0, hline⟩ :=
    clock_of_injective_ray_image hst.le hf hi v hv himage
  have hnorm (u : ℝ) (hu : u ∈ Icc s t) : ‖f u‖ = d * ρ u := by
    rw [hline u hu, norm_mul, hv, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hρ0 u hu)]
  have hlength := model_ray_integral_of_monotone_clock m hm hst hf ρ hρc hρm d hρ0 v hv hline
  have hsNorm := hnorm s (left_mem_Icc.mpr hst.le)
  have htNorm := hnorm t (right_mem_Icc.mpr hst.le)
  rw [← hsNorm, ← htNorm] at hlength
  exact hlength

/-- The same original native subinterval length is its actual normalized-coordinate integral. -/
theorem native_quadratic_lengthOn_eq_model_integral
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (z₀ : UpperHalfPlane) (m : ℕ) (ξ : ℂ → ℂ) (r : ℝ), 0 < r →
        closedBall (z₀ : ℂ) r ⊆ upperHalf →
        (∀ z ∈ closedBall (z₀ : ℂ) r, AnalyticAt ℂ ξ z ∧ deriv ξ z ≠ 0 ∧
          ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) →
        InjOn ξ (closedBall (z₀ : ℂ) r) →
        ∀ {a b : UpperHalfPlane} (L : Path a b) (s t : ℝ),
          0 ≤ s → s < t → t ≤ 1 →
          (∃ K : NNReal, LipschitzOnWith K (fun u : ℝ => (L.extend u : ℂ)) (Icc s t)) →
          (∀ u ∈ Icc s t, (L.extend u : ℂ) ∈ ball (z₀ : ℂ) r) →
          phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) L s t =
            ∫⁻ u in Ioo s t,
              phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)
                (ξ (L.extend u : ℂ)) *
              ‖deriv (fun v : ℝ => ξ (L.extend v : ℂ)) u‖ₑ := by
  exact native_lengthOn_eq_model_integral R q (Γ := Γ) (p := p)

/-- A genuine normalized coordinate gives a native neighborhood and a lower bound for every actual path. -/
theorem native_quadratic_model_neighborhood
    {X : Type*} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (z₀ : UpperHalfPlane) (m : ℕ) (ξ : ℂ → ℂ),
        AnalyticAt ℂ ξ (z₀ : ℂ) → ξ (z₀ : ℂ) = 0 → deriv ξ (z₀ : ℂ) ≠ 0 →
        (∀ᶠ z in 𝓝 (z₀ : ℂ),
          ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) →
        ∃ (r : ℝ) (W : Set UpperHalfPlane), 0 < r ∧ W ∈ 𝓝 z₀ ∧
          closedBall (z₀ : ℂ) r ⊆ upperHalf ∧
          (∀ z ∈ closedBall (z₀ : ℂ) r, AnalyticAt ℂ ξ z ∧ deriv ξ z ≠ 0 ∧
            ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) ∧
          InjOn ξ (closedBall (z₀ : ℂ) r) ∧
          ∀ a ∈ W, ∀ b ∈ W, ∀ δ : Path a b,
            metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
              (ξ (a : ℂ)) (ξ (b : ℂ)) ≤ phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ := by
  exact native_model_neighborhood R q hq (Γ := Γ) (p := p)

end LowDimensionalTopology.Geometry.Teichmuller
