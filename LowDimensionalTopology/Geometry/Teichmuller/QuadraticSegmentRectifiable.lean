/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticSegmentDirection

/-! A continuous quadratic segment is rectifiable in the plane and remains
a segment under increasing changes of parameter, including at singular ends. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuadraticArc
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

open Metric Auxiliary.RegularArc

theorem chart (x : ℍ) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    (chartAt ℂ x : ℍ → ℂ) = UpperHalfPlane.coe := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  have hx := chart_mem_atlas ℂ x
  change chartAt ℂ x ∈ ({UpperHalfPlane.ofComplex.symm} :
    Set (OpenPartialHomeomorph ℍ ℂ)) at hx
  rw [Set.mem_singleton_iff.mp hx]
  rfl

variable {a b : ℍ}

theorem reparam_segment {Q : HolomorphicQuadraticDifferential upperHalfNativeSurface.toRiemannAtlas}
    (L : Path a b) (h : IsQuadraticSegment upperHalfNativeSurface Q L.toContinuousMap)
    (e : unitInterval ≃ₜ unitInterval) (he : StrictMono e) (h0 : e 0 = 0) (h1 : e 1 = 1) :
    IsQuadraticSegment upperHalfNativeSurface Q
      (L.reparam e e.continuous h0 h1).toContinuousMap := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  refine ⟨h.1.comp e.injective, fun t ht ht' => ?_⟩
  have hl : 0 < e t := h0 ▸ he (show (0 : unitInterval) < t from ht)
  have hr : e t < 1 := h1 ▸ he (show t < (1 : unitInterval) from ht')
  obtain ⟨hreg, d, hds, hda, hd0, hdq, u, v, hu, hv, hm, him⟩ := h.2 (e t) hl hr
  have hlu : e.symm u < t := he.lt_iff_lt.mp (by rw [e.apply_symm_apply]; exact hu)
  have hrv : t < e.symm v := he.lt_iff_lt.mp (by rw [e.apply_symm_apply]; exact hv)
  have hmap : e '' Icc (e.symm u) (e.symm v) = Icc u v := by
    rw [ContinuousOn.image_Icc_of_monotoneOn (hlu.trans hrv).le e.continuous.continuousOn
      (he.monotone.monotoneOn _), e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨hreg, d, hds, hda, hd0, hdq, e.symm u, e.symm v, hlu, hrv, ?_, ?_⟩
  · intro s hs
    exact hm (e s) (hmap ▸ mem_image_of_mem e hs)
  · let G := fun s => d (chartAt ℂ (L (e t)) (L s))
    change (G ∘ e) '' Icc (e.symm u) (e.symm v) =
      segment ℝ (G (e (e.symm u))) (G (e (e.symm v)))
    rw [image_comp, hmap, e.apply_symm_apply, e.apply_symm_apply]
    exact him

theorem naturalInterior_of_segment (ψ : ℂ → ℂ) (hψ : DifferentiableOn ℂ ψ upperHalf)
    (L : Path a b) (h : IsQuadraticSegment upperHalfNativeSurface
      (upperHalfNativeQuadratic ψ hψ) L.toContinuousMap) :
    NaturalInterior (fun u : ℝ => (L.extend u : ℂ)) ψ := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  intro t ht
  let s : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
  obtain ⟨hreg, e, _, han, _, hq, u, v, hu, hv, hm, him⟩ := h.2 s ht.1 ht.2
  rw [chart (L.toContinuousMap s)] at hreg hm him
  have hs : (L s : ℂ) ∈ e.source := (hm s ⟨hu.le, hv.le⟩).2
  have hd : deriv (e : ℂ → ℂ) (L s) ≠ 0 := by
    intro he
    exact hreg ((hq _ hs).symm.trans (by rw [he]; simp))
  let A : ℂ := e (L u)
  let B : ℂ := e (L v)
  have hAB : B - A ≠ 0 := sub_ne_zero.mpr fun he =>
    (hu.trans hv).ne (h.1 (UpperHalfPlane.coe_injective (e.injOn
      (hm u (left_mem_Icc.mpr (hu.trans hv).le)).2 (hm v (right_mem_Icc.mpr (hu.trans hv).le)).2
        he.symm)))
  have hall : ∀ᶠ w in 𝓝 t, (L.extend w : ℂ) ∈ e.source ∧
      e (L.extend w : ℂ) ∈ segment ℝ A B := by
    filter_upwards [Icc_mem_nhds (show (u : ℝ) < t from hu) (show t < (v : ℝ) from hv)]
      with w hw
    let j : unitInterval := ⟨w, u.property.1.trans hw.1, hw.2.trans v.property.2⟩
    rw [L.extend_apply j.property]
    refine ⟨(hm j hw).2, ?_⟩
    exact him.subset (mem_image_of_mem _ (show j ∈ Icc u v from hw))
  refine ⟨e, ⟨by dsimp only; rw [L.extend_apply (show t ∈ Icc (0 : ℝ) 1 from s.property)]; exact han _ hs,
    by dsimp only; rw [L.extend_apply (show t ∈ Icc (0 : ℝ) 1 from s.property)]; exact hd, A, B - A, hAB, ?_⟩, ?_⟩
  · filter_upwards [hall.filter_mono nhdsWithin_le_nhds] with w hw
    obtain ⟨x, y, _, _, hxy, he⟩ := hw.2
    refine ⟨y, ?_⟩
    rw [← he, show x = 1 - y by linarith, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  · filter_upwards [hall] with w hw
    refine ⟨han _ hw.1, ?_⟩
    rw [hq _ hw.1]
    exact Set.indicator_of_mem (show (L.extend w : ℂ) ∈ upperHalf from (L.extend w).im_pos) ψ

theorem plane_injOn (L : Path a b) (hi : Function.Injective L) :
    InjOn (fun u : ℝ => (L.extend u : ℂ)) (Icc 0 1) := by
  intro x hx y hy he
  have h := UpperHalfPlane.coe_injective he
  rw [L.extend_apply hx, L.extend_apply hy] at h
  exact congrArg Subtype.val (hi h)

variable {X : Type*} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}

theorem straight_endpoint (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (L : Path a b), IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
      ∀ first : Bool, ∃ e, StraightAt (fun u : ℝ => (L.extend u : ℂ)) e
        (if first then 0 else 1) := by
  let := R.connectedSpace
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  let := upperHalfNativeSurface.connectedSpace
  let := upperHalfNativeSurface.t2Space
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  intro L hSeg first
  let t₀ : ℝ := if first then 0 else 1
  let z₀ : UpperHalfPlane := if first then a else b
  have hstart : L.extend t₀ = z₀ := by
    cases first
    · exact L.extend_one
    · exact L.extend_zero
  have hne : (qH : ℍ → ℂ → ℂ) ≠ 0 := by
    obtain ⟨z, hz, hψz⟩ := utm_liftQD_ne q.property (fun h => hq (Subtype.ext h)) hp
    intro hzero
    have heq := congrFun (congrFun hzero ⟨z, hz⟩) z
    change upperHalf.indicator ψ z = 0 at heq
    rw [Set.indicator_of_mem hz] at heq
    exact hψz heq
  obtain ⟨m, ξ, hξ, hξ0, hξd, hξq⟩ := s25e_natural_chart qH.property hne z₀
  have hcenter : chartAt ℂ z₀ z₀ = (z₀ : ℂ) := congrFun (chart z₀) z₀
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
      exact native_quadratic_ordinary_endpoint_ray_of_segment R q hq hp L hSeg first hψne
        ξ hξ hξ0 hξd hderiv
    · have hψ0 : ψ (z₀ : ℂ) = 0 := by
        have h := hξψ.self_of_nhds
        rw [hξ0, zero_pow hm.ne', mul_zero, zero_mul] at h
        exact h
      exact native_quadratic_zero_endpoint_ray_of_segment R q hq hp L hSeg first hψ0
        m hm ξ hξ hξ0 hξd hξψ
  obtain ⟨ε, hε, _, v, hv, htail⟩ := htail
  refine ⟨ξ, ?_, ?_, 0, v, norm_ne_zero_iff.mp (by rw [hv]; norm_num), ?_⟩
  · change AnalyticAt ℂ ξ (L.extend t₀)
    rwa [hstart]
  · change deriv ξ (L.extend t₀) ≠ 0
    rwa [hstart]
  cases first
  · change ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 1, ∃ s : ℝ, ξ (L.extend u) = 0 + (s : ℂ) * v
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show 1 - ε < (1 : ℝ) by linarith))] with u hu hu'
    obtain ⟨s, _, hs⟩ := htail (1-u) ⟨sub_nonneg.mpr hu.2, by linarith⟩
    exact ⟨s, by simpa using hs⟩
  · change ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0, ∃ s : ℝ, ξ (L.extend u) = 0 + (s : ℂ) * v
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
      with u hu hu'
    obtain ⟨s, _, hs⟩ := htail u ⟨hu.1, hu'.le⟩
    exact ⟨s, by simpa using hs⟩

/-- A genuine increasing homeomorphism of the closed interval and one
unit scalar suffice to obtain a horizontal Lipschitz representative. -/
theorem normalize_segment (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (L : Path a b), IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
        ∃ (e : unitInterval ≃ₜ unitInterval) (_ : StrictMono e)
          (h0 : e 0 = 0) (h1 : e 1 = 1) (c : ℂ) (K : ℝ≥0),
          let d := fun u : ℝ => ((L.reparam e e.continuous h0 h1).extend u : ℂ)
          ‖c‖ = 1 ∧ LipschitzOnWith K d (Icc 0 1) ∧
            IsHorizontalArc (fun z => c * utm_liftQD (q : X → ℂ → ℂ) p z) d 0 1 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro L h
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  have hψ := utm_liftQD_differentiableOn q.property hp
  have hBV : BoundedVariationOn (fun u : ℝ => (L.extend u : ℂ)) (Icc 0 1) := by
    apply bounded_variation (UpperHalfPlane.continuous_coe.comp L.continuous_extend)
      (plane_injOn L h.1)
    intro t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · subst t
      exact straight_endpoint R q hq hp L h true
    rcases ht.2.eq_or_lt with h1 | h1
    · subst t
      exact straight_endpoint R q hq hp L h false
    obtain ⟨e, he, _⟩ := naturalInterior_of_segment ψ hψ L h t ⟨h0, h1⟩
    exact ⟨e, he⟩
  obtain ⟨e, he, h0, h1, l, hl, hlip, hlen⟩ := normalized_clock L h.1 hBV
  let δ := L.reparam e e.continuous h0 h1
  have hδ := reparam_segment L h e he h0 h1
  have hBV' : BoundedVariationOn (fun u : ℝ => (δ.extend u : ℂ)) (Icc 0 1) :=
    hlip.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc _ _)
  obtain ⟨c, hc, hhor⟩ := horizontal_after_unit_rotation hl
    (UpperHalfPlane.continuous_coe.comp δ.continuous_extend) (plane_injOn δ hδ.1)
    hBV' hlen (naturalInterior_of_segment ψ hψ δ hδ)
  exact ⟨e, he, h0, h1, c, _, hc, hlip, hhor⟩

end LowDimensionalTopology.Geometry.Teichmuller.QuadraticArc
