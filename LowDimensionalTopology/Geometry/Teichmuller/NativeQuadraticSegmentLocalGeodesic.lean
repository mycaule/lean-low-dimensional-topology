module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticSegmentModelIntegrals
import all LowDimensionalTopology.Geometry.Teichmuller.QuadraticSegmentModelIntegrals

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticOrdinaryEndpointRay
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticZeroEndpointRay
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegments
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticUpperHalfDistance
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.UniformizedUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.NativeLiftedQuadraticIntervalLength
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticProjectionDistance
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The same smooth segment in its actual quadratic metric

The ordinary zero coordinate and the original path are retained in every
length comparison. A segment's parameter is allowed to have zero velocity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal ContDiff Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem native_segment_endpoint_local_minimum
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface L →
        IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
        ∀ first : Bool, ∃ δ : ℝ, 0 < δ ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            (if first then 0 else 1) - δ < s → s < t → t < (if first then 0 else 1) + δ →
            phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) L s t =
              phiDistRS (qH : UpperHalfPlane → ℂ → ℂ) (L.extend s) (L.extend t) := by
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
  intro a b L hSmooth hSeg first
  let t₀ : ℝ := if first then 0 else 1
  let z₀ : UpperHalfPlane := if first then a else b
  have hstart : L.extend t₀ = z₀ := by
    cases first
    · exact L.extend_one
    · exact L.extend_zero
  have hne := native_lifted_coefficient_ne_zero R q hq hp
  obtain ⟨m, ξ, hξ, hξ0, hξd, hξq⟩ := s25e_natural_chart qH.property hne z₀
  have hchart := native_chartAt z₀
  have hcenter : chartAt ℂ z₀ z₀ = (z₀ : ℂ) := by rw [hchart]; rfl
  rw [hcenter] at hξ hξ0 hξd hξq
  have hξψ : ∀ᶠ z in 𝓝 (z₀ : ℂ),
      ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2 := by
    filter_upwards [hξq, isOpen_upperHalf.mem_nhds z₀.im_pos] with z hz hzH
    change upperHalf.indicator ψ z = _ at hz
    rwa [Set.indicator_of_mem hzH] at hz
  have htail : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ v : ℂ, ‖v‖ = 1 ∧
      ∀ u ∈ Icc (0 : ℝ) ε, ∃ r : ℝ, 0 ≤ r ∧
        ξ (L.extend (if first then u else 1 - u) : ℂ) = (r : ℂ) * v := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst m
      have hconst : ψ (z₀ : ℂ) = deriv ξ (z₀ : ℂ) ^ 2 := by
        have h := hξψ.self_of_nhds
        norm_num at h
        exact h
      have hψne : ψ (z₀ : ℂ) ≠ 0 := by
        rw [hconst]
        exact pow_ne_zero 2 hξd
      have hderiv : ∀ᶠ z in 𝓝 (z₀ : ℂ), deriv ξ z ^ 2 = ψ z :=
        hξψ.mono fun z hz => by norm_num at hz; exact hz.symm
      exact nativeQuadraticOrdinaryEndpointRay R q hq (Γ := Γ) (p := p) hp L hSmooth hSeg first hψne
        ξ hξ hξ0 hξd hderiv
    · have hψ0 : ψ (z₀ : ℂ) = 0 := by
        have h := hξψ.self_of_nhds
        rw [hξ0, zero_pow hm.ne', mul_zero, zero_mul] at h
        exact h
      exact nativeQuadraticZeroEndpointRay R q hq (Γ := Γ) (p := p) hp L hSmooth hSeg first hψ0
        m hm ξ hξ hξ0 hξd hξψ
  obtain ⟨ε, hε, _hε1, v, hv, htail⟩ := htail
  obtain ⟨r, W, hr, hW, hsub, han, hinj, hlower⟩ :=
    native_model_neighborhood R q hq hp z₀ m ξ hξ hξ0 hξd hξψ
  have hN : {u : ℝ | L.extend u ∈ W ∧ (L.extend u : ℂ) ∈ ball (z₀ : ℂ) r} ∈ 𝓝 t₀ := by
    have hNW : {u : ℝ | L.extend u ∈ W} ∈ 𝓝 t₀ :=
      L.continuous_extend.continuousAt.preimage_mem_nhds (by rw [hstart]; exact hW)
    have hNB : {u : ℝ | (L.extend u : ℂ) ∈ ball (z₀ : ℂ) r} ∈ 𝓝 t₀ :=
      (UpperHalfPlane.continuous_coe.comp L.continuous_extend).continuousAt.preimage_mem_nhds
        (by
          change ball (z₀ : ℂ) r ∈ 𝓝 (L.extend t₀ : ℂ)
          rw [hstart]
          exact isOpen_ball.mem_nhds (mem_ball_self hr))
    exact inter_mem hNW hNB
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 hN
  let η : ℝ := min ε δ₀ / 2
  have hη : 0 < η := div_pos (lt_min hε hδ₀) (by norm_num)
  have hηε : η ≤ ε := by dsimp only [η]; linarith [min_le_left ε δ₀]
  have hηδ : η < δ₀ := by dsimp only [η]; linarith [min_le_right ε δ₀]
  obtain ⟨K, hK⟩ := nativeH_lipschitz_of_length_lt_top (qH : UpperHalfPlane → ℂ → ℂ) L
    (quadraticLengthPath_lt_top_of_piecewiseSmooth upperHalfNativeSurface qH L hSmooth)
  refine ⟨η / 2, div_pos hη (by norm_num), ?_⟩
  intro s hs t ht hleft hst hright
  have hnear : ∀ u ∈ Icc s t, |u - t₀| < η := by
    intro u hu
    apply abs_lt.mpr
    change t₀ - η / 2 < s at hleft
    change t < t₀ + η / 2 at hright
    constructor <;> linarith [hu.1, hu.2]
  have hu01 : ∀ u ∈ Icc s t, u ∈ Icc (0 : ℝ) 1 :=
    fun u hu => ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have hdata : ∀ u ∈ Icc s t, L.extend u ∈ W ∧ (L.extend u : ℂ) ∈ ball (z₀ : ℂ) r := by
    intro u hu
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    exact (hnear u hu).trans hηδ
  have hRay : ∀ u ∈ Icc s t, ∃ r : ℝ, 0 ≤ r ∧ ξ (L.extend u : ℂ) = (r : ℂ) * v := by
    intro u hu
    have hc := hnear u hu
    have hI := hu01 u hu
    cases first
    · have hpar : 1 - u ∈ Icc (0 : ℝ) ε := by
        change |u - 1| < η at hc
        obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
        constructor <;> linarith [hI.1, hI.2]
      obtain ⟨r', hr', heq⟩ := htail (1 - u) hpar
      change ξ (L.extend (1 - (1 - u)) : ℂ) = (r' : ℂ) * v at heq
      rw [show (1 : ℝ) - (1 - u) = u by ring] at heq
      exact ⟨r', hr', heq⟩
    · have hpar : u ∈ Icc (0 : ℝ) ε := by
        change |u - 0| < η at hc
        obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
        constructor <;> linarith [hI.1, hI.2]
      exact htail u hpar
  have hKst := hK.mono (Icc_subset_Icc hs.1 ht.2)
  obtain ⟨Kξ, hKξ⟩ := s25e_comp_lipschitz isOpen_ball
    (fun z hz => (han z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt)
    hKst (fun u hu => (hdata u hu).2)
  have hi : InjOn (fun u : ℝ => ξ (L.extend u : ℂ)) (Icc s t) := by
    intro u hu w hw heq
    have hco := hinj (ball_subset_closedBall (hdata u hu).2)
      (ball_subset_closedBall (hdata w hw).2) heq
    have hpath : L ⟨u, hu01 u hu⟩ = L ⟨w, hu01 w hw⟩ := by
      have h := UpperHalfPlane.coe_injective hco
      simpa only [L.extend_apply (hu01 u hu), L.extend_apply (hu01 w hw)] using h
    exact congrArg (fun z : unitInterval => (z : ℝ)) (hSeg.1 hpath)
  apply le_antisymm
  · rw [native_lengthOn_eq_model_integral R q hp z₀ m ξ r hr hsub han hinj
      L s t hs.1 hst ht.2 ⟨K, hKst⟩ (fun u hu => (hdata u hu).2)]
    have hcost := model_cost_le_distance_of_ray_image m hst hKξ hi v hv hRay
    exact hcost.trans (le_iInf fun δ =>
      hlower (L.extend s) (hdata s (left_mem_Icc.mpr hst.le)).1
        (L.extend t) (hdata t (right_mem_Icc.mpr hst.le)).1 δ)
  · obtain ⟨δ, _, hδ⟩ := s25i_subpath_length (q := (qH : UpperHalfPlane → ℂ → ℂ)) L hs.1 hst ht.2
    exact (iInf_le _ δ).trans hδ

private theorem native_segment_interior_local_minimum
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface L →
        IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
        ∀ t₀ : ℝ, 0 < t₀ → t₀ < 1 → ∃ δ : ℝ, 0 < δ ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            t₀ - δ < s → s < t → t < t₀ + δ →
            phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) L s t =
              phiDistRS (qH : UpperHalfPlane → ℂ → ℂ) (L.extend s) (L.extend t) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b L hSmooth hSeg t₀ ht₀0 ht₀1
  let u₀ : unitInterval := ⟨t₀, ht₀0.le, ht₀1.le⟩
  let z₀ : UpperHalfPlane := L u₀
  have hstart : L.extend t₀ = z₀ := L.extend_apply u₀.property
  obtain ⟨hreg, e, hEtar, hEan, hE0, hEcoeff, ta, tb, hat, hbt, hmap, himage⟩ :=
    hSeg.2 u₀ ht₀0 ht₀1
  rw [native_chartAt_fun (L.toContinuousMap u₀)] at hreg hE0 hmap himage
  change e.source ⊆ (chartAt ℂ z₀).target at hEtar
  have habT : ta < tb := hat.trans hbt
  have hchart := native_chartAt z₀
  have hEs0 : (z₀ : ℂ) ∈ e.source := by
    have h := (hmap u₀ ⟨hat.le, hbt.le⟩).2
    exact h
  have hEa : AnalyticAt ℂ (e : ℂ → ℂ) (z₀ : ℂ) := hEan _ hEs0
  have hE0' : e (z₀ : ℂ) = 0 := hE0
  have hreg' : (qH : UpperHalfPlane → ℂ → ℂ) z₀ (z₀ : ℂ) ≠ 0 := hreg
  have hEd : deriv (e : ℂ → ℂ) (z₀ : ℂ) ≠ 0 := by
    intro hzero
    apply hreg'
    have heq := hEcoeff _ hEs0
    change deriv (e : ℂ → ℂ) (z₀ : ℂ) ^ 2 =
      (qH : UpperHalfPlane → ℂ → ℂ) z₀ (z₀ : ℂ) at heq
    rw [← heq, hzero]
    norm_num
  have htarget : (chartAt ℂ z₀).target = upperHalf := by
    rw [hchart]
    change (UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph
      UpperHalfPlane.coe).target = _
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, UpperHalfPlane.range_coe]
    rfl
  have hψnormal : ∀ᶠ z in 𝓝 (z₀ : ℂ),
      ψ z = (((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * e z ^ 0 * deriv (e : ℂ → ℂ) z ^ 2 := by
    filter_upwards [e.open_source.mem_nhds hEs0] with z hz
    have h := hEcoeff z hz
    have hzH : z ∈ upperHalf := by
      rw [← htarget]
      exact hEtar hz
    change deriv (e : ℂ → ℂ) z ^ 2 = upperHalf.indicator ψ z at h
    rw [Set.indicator_of_mem hzH] at h
    norm_num
    exact h.symm
  obtain ⟨r, W, hr, hW, hsub, han, hinj, hlower⟩ :=
    native_model_neighborhood R q hq hp z₀ 0 (e : ℂ → ℂ) hEa hE0' hEd hψnormal
  have hN : Ioo (ta : ℝ) (tb : ℝ) ∩
      {u : ℝ | L.extend u ∈ W ∧ (L.extend u : ℂ) ∈ ball (z₀ : ℂ) r} ∈ 𝓝 t₀ := by
    have hNW : {u : ℝ | L.extend u ∈ W} ∈ 𝓝 t₀ :=
      L.continuous_extend.continuousAt.preimage_mem_nhds (by rw [hstart]; exact hW)
    have hNB : {u : ℝ | (L.extend u : ℂ) ∈ ball (z₀ : ℂ) r} ∈ 𝓝 t₀ :=
      (UpperHalfPlane.continuous_coe.comp L.continuous_extend).continuousAt.preimage_mem_nhds
        (by
          change ball (z₀ : ℂ) r ∈ 𝓝 (L.extend t₀ : ℂ)
          rw [hstart]
          exact isOpen_ball.mem_nhds (mem_ball_self hr))
    exact inter_mem (isOpen_Ioo.mem_nhds ⟨hat, hbt⟩) (inter_mem hNW hNB)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hsrca : (L ta : ℂ) ∈ e.source := by
    exact (hmap ta (left_mem_Icc.mpr habT.le)).2
  have hsrcb : (L tb : ℂ) ∈ e.source := by
    exact (hmap tb (right_mem_Icc.mpr habT.le)).2
  have hAB : e (L ta : ℂ) ≠ e (L tb : ℂ) := by
    intro heq
    have hc := e.injOn hsrca hsrcb heq
    exact habT.ne (hSeg.1 (UpperHalfPlane.coe_injective hc))
  obtain ⟨K, hK⟩ := nativeH_lipschitz_of_length_lt_top (qH : UpperHalfPlane → ℂ → ℂ) L
    (quadraticLengthPath_lt_top_of_piecewiseSmooth upperHalfNativeSurface qH L hSmooth)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro s hs t ht hleft hst hright
  have hu01 : ∀ u ∈ Icc s t, u ∈ Icc (0 : ℝ) 1 :=
    fun u hu => ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have hdata : ∀ u ∈ Icc s t, u ∈ Ioo (ta : ℝ) (tb : ℝ) ∧
      L.extend u ∈ W ∧ (L.extend u : ℂ) ∈ ball (z₀ : ℂ) r := by
    intro u hu
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hKst := hK.mono (Icc_subset_Icc hs.1 ht.2)
  obtain ⟨Kξ, hKξ⟩ := s25e_comp_lipschitz isOpen_ball
    (fun z hz => (han z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt)
    hKst (fun u hu => (hdata u hu).2.2)
  have hi : InjOn (fun u : ℝ => e (L.extend u : ℂ)) (Icc s t) := by
    intro u hu w hw heq
    have hc := hinj (ball_subset_closedBall (hdata u hu).2.2)
      (ball_subset_closedBall (hdata w hw).2.2) heq
    have hpath : L ⟨u, hu01 u hu⟩ = L ⟨w, hu01 w hw⟩ := by
      have h := UpperHalfPlane.coe_injective hc
      simpa only [L.extend_apply (hu01 u hu), L.extend_apply (hu01 w hw)] using h
    exact congrArg (fun z : unitInterval => (z : ℝ)) (hSeg.1 hpath)
  have hImage : ∀ u ∈ Icc s t,
      e (L.extend u : ℂ) ∈ segment ℝ (e (L ta : ℂ)) (e (L tb : ℂ)) := by
    intro u hu
    have huT : (⟨u, hu01 u hu⟩ : unitInterval) ∈ Icc ta tb :=
      ⟨(hdata u hu).1.1.le, (hdata u hu).1.2.le⟩
    have hm : e (L ⟨u, hu01 u hu⟩ : ℂ) ∈
        (fun w : unitInterval => e (L w : ℂ)) '' Icc ta tb :=
      ⟨⟨u, hu01 u hu⟩, huT, rfl⟩
    change (fun w : unitInterval => e (L w : ℂ)) '' Icc ta tb =
      segment ℝ (e (L ta : ℂ)) (e (L tb : ℂ)) at himage
    rw [himage] at hm
    simpa only [L.extend_apply (hu01 u hu)] using hm
  apply le_antisymm
  · rw [native_lengthOn_eq_model_integral R q hp z₀ 0 (e : ℂ → ℂ) r hr hsub han hinj
      L s t hs.1 hst ht.2 ⟨K, hKst⟩ (fun u hu => (hdata u hu).2.2)]
    have hcost := model_flat_cost_le_distance_of_segment_image hst hKξ hi
      (e (L ta : ℂ)) (e (L tb : ℂ)) hAB hImage
    exact hcost.trans (le_iInf fun δ =>
      hlower (L.extend s) (hdata s (left_mem_Icc.mpr hst.le)).2.1
        (L.extend t) (hdata t (right_mem_Icc.mpr hst.le)).2.1 δ)
  · obtain ⟨δ, _, hδ⟩ := s25i_subpath_length (q := (qH : UpperHalfPlane → ℂ → ℂ)) L hs.1 hst ht.2
    exact (iInf_le _ δ).trans hδ

/-- The SAME source-smooth segment is locally shortest in its actual native
metric. Only the two explicit classical endpoint image inputs are deferred. -/
theorem native_sourceSmooth_segment_isPhiGeodesic
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface L →
        IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) L := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b L hSmooth hSeg
  refine ⟨?_, Or.inr (nativePathHasNoPause_of_injective L hSeg.1)⟩
  intro t₀ ht₀
  by_cases h0 : t₀ = 0
  · subst t₀
    exact native_segment_endpoint_local_minimum R q hq hp L hSmooth hSeg true
  by_cases h1 : t₀ = 1
  · subst t₀
    exact native_segment_endpoint_local_minimum R q hq hp L hSmooth hSeg false
  have ht₀0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm h0)
  have ht₀1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 h1
  exact native_segment_interior_local_minimum R q hq hp L hSmooth hSeg t₀ ht₀0 ht₀1

end LowDimensionalTopology.Geometry.Teichmuller
