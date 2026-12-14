/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticSegmentRectifiable
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHorizontalLeafSegments
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.RegularArcSmoothClock

/-! Regular parametrizations up to the zero endpoints of horizontal loop arcs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuadraticArc
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

open Metric Auxiliary.RegularArc

open LowDimensionalTopology.Unproved.Teichmuller

variable {a : ℍ} (C : Path a a)

/-- Return from the affine clock of a subpath to the same side of the
original parametrization, including a one-sided endpoint. -/
theorem straightWithin_of_subpath {s t : unitInterval} (hst : s < t)
    {x : ℝ} (hx : x ∈ Icc (s : ℝ) (t : ℝ)) (e : ℂ → ℂ)
    (he : StraightAt (fun u : ℝ => ((C.subpath s t).extend u : ℂ)) e
      ((x - s) / (t - s))) :
    StraightWithin (fun u : ℝ => (C.extend u : ℂ)) e x (Icc (s : ℝ) (t : ℝ)) := by
  let b : ℝ → ℝ := fun u => (u - s) / (t - s)
  have hpos : 0 < (t : ℝ) - s := sub_pos.mpr hst
  have hb : MapsTo b (Icc (s : ℝ) (t : ℝ)) (Icc 0 1) := by
    intro u hu
    exact ⟨div_nonneg (sub_nonneg.mpr hu.1) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub hu.2 le_rfl)⟩
  have hcb : Continuous b := by unfold b; fun_prop
  have hcomp (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) :
      (C.subpath s t).extend (b u) = C.extend u := by
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩
    rw [Path.extend_apply _ (hb hu), C.extend_apply hu']
    apply congrArg C
    apply Subtype.ext
    change (Icc.convexComb s t ⟨b u, hb hu⟩ : ℝ) = u
    rw [Icc.coe_convexComb]
    dsimp only [b]
    field_simp
    ring
  obtain ⟨ha, hd, A, v, hv, h⟩ := he
  change AnalyticAt ℂ e ((C.subpath s t).extend (b x)) at ha
  change deriv e ((C.subpath s t).extend (b x)) ≠ 0 at hd
  rw [hcomp x hx] at ha hd
  refine ⟨ha, hd, A, v, hv, ?_⟩
  have ht : Tendsto b (𝓝[Icc (s : ℝ) (t : ℝ)] x) (𝓝[Icc 0 1] (b x)) :=
    hcb.continuousWithinAt.tendsto_nhdsWithin hb
  filter_upwards [self_mem_nhdsWithin, ht.eventually h] with u hu hu'
  rw [← hcomp u hu]
  exact hu'

/-- Every interior time of a subpath has a regular quadratic chart and
both end times have a regular chart straightening their respective tails. -/
theorem straight_at_all {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {s t : unitInterval}, s < t →
        IsQuadraticSegment upperHalfNativeSurface qH (C.subpath s t).toContinuousMap →
        ∀ x ∈ Icc (s : ℝ) (t : ℝ), ∃ e, StraightWithin
          (fun u : ℝ => (C.extend u : ℂ)) e x (Icc (s : ℝ) (t : ℝ)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro s t hst hs x hx
  have hpos : 0 < (t : ℝ) - s := sub_pos.mpr hst
  have ht : (x - s) / (t - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub hx.2 le_rfl)⟩
  suffices ∃ e, StraightAt (fun u : ℝ => ((C.subpath s t).extend u : ℂ)) e
      ((x - s) / (t - s)) by
    obtain ⟨e, he⟩ := this
    exact ⟨e, straightWithin_of_subpath C hst hx e he⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]
    exact straight_endpoint R q hq hp _ hs true
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1]
    exact straight_endpoint R q hq hp _ hs false
  obtain ⟨e, he, _⟩ := naturalInterior_of_segment _ (utm_liftQD_differentiableOn q.property hp)
    _ hs _ ⟨h0, h1⟩
  exact ⟨e, he⟩

private theorem proper_interval {s t : unitInterval} (hst : s < t)
    {x : ℝ} (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
    ∃ u v : unitInterval, u < v ∧ (0 < u ∨ v < 1) ∧ s ≤ u ∧ v ≤ t ∧
      x ∈ Icc (u : ℝ) (v : ℝ) ∧ Icc (u : ℝ) (v : ℝ) ∈ 𝓝[Icc (s : ℝ) (t : ℝ)] x := by
  let j : unitInterval := ⟨x, s.property.1.trans hx.1, hx.2.trans t.property.2⟩
  rcases (show j ≤ t from hx.2).eq_or_lt with he | hxt
  · obtain ⟨u, hu, hu'⟩ := exists_between hst
    have huX : (u : ℝ) < x := (show u < j by rwa [he])
    refine ⟨u, t, hu', Or.inl (bot_le.trans_lt hu), hu.le, le_rfl, ⟨huX.le, hx.2⟩, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds huX)]
      with y hy hy'
    exact ⟨hy'.le, hy.2⟩
  · obtain ⟨v, hv, hv'⟩ := exists_between hxt
    have hxv : x < (v : ℝ) := hv
    refine ⟨s, v, lt_of_le_of_lt (show s ≤ j from hx.1) hv, Or.inr (hv'.trans_le le_top),
      le_rfl, hv'.le, ⟨hx.1, hxv.le⟩, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hxv)]
      with y hy hy'
    exact ⟨hy.1, hy'.le⟩

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}

theorem loop_arc_regular_image (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      IsActualHorizontalLeafLoop ψ C →
      ∀ s t : unitInterval, s < t → (∀ u ∈ Ioo s t, ψ (C u : ℂ) ≠ 0) →
        ∀ x ∈ Icc (s : ℝ) (t : ℝ),
          ∃ (a b : ℝ) (r : ℝ → ℝ) (g : ℝ → ℂ), 0 ≤ a ∧ b ≤ 1 ∧ x ∈ Icc a b ∧
            Icc a b ∈ 𝓝[Icc (s : ℝ) (t : ℝ)] x ∧
            ContinuousOn r (Icc a b) ∧ MonotoneOn r (Icc a b) ∧
            EqOn (fun u : ℝ => (C.extend u : ℂ)) (g ∘ r) (Icc a b) ∧
            ∀ y ∈ Icc (r a) (r b), ContDiffAt ℝ ∞ g y ∧ deriv g y ≠ 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp _ψ hC s t hst hreg x hx
  obtain ⟨u, v, huv, hpr, hsu, hvt, hx', hn⟩ := proper_interval hst hx
  have hseg := native_horizontal_leaf_subpath_isQuadraticSegment R q hq hp C hC u v huv hpr
    fun y hy => hreg y ⟨hsu.trans_lt hy.1, hy.2.trans_le hvt⟩
  obtain ⟨e, he⟩ := straight_at_all C R q hq hp huv hseg x hx'
  have hi : InjOn (fun z : ℝ => (C.extend z : ℂ)) (Icc (u : ℝ) (v : ℝ)) := by
    intro z hz w hw h
    have h' := UpperHalfPlane.coe_injective h
    have hsub := Icc_subset_Icc u.property.1 v.property.2
    rw [C.extend_apply (hsub hz), C.extend_apply (hsub hw)] at h'
    exact congrArg Subtype.val (leaf_loop_injOn_proper_interval C hC.1 hpr hz hw h')
  obtain ⟨a, b, _, _, r, g, ha, hb, hxab, hlocal, _, hr, hm, hf, _, hg⟩ :=
    patch_within hx' (UpperHalfPlane.continuous_coe.comp C.continuous_extend)
      ⟨_, self_mem_nhdsWithin, hi⟩ he
  exact ⟨a, b, r, g, u.property.1.trans ha, hb.trans v.property.2, hxab,
    nhdsWithin_le_of_mem hn hlocal, hr, hm, hf, hg⟩

theorem loop_arc_boundedVariation (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      IsActualHorizontalLeafLoop ψ C →
      ∀ s t : unitInterval, s < t → (∀ u ∈ Ioo s t, ψ (C u : ℂ) ≠ 0) →
        BoundedVariationOn (fun u : ℝ => (C.extend u : ℂ)) (Icc (s : ℝ) (t : ℝ)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp _ψ hC s t hst hreg
  apply boundedVariationOn_Icc_of_nhdsWithin
  intro x hx
  obtain ⟨_, _, _, _, _, _, hm, hn, hr, hs, hf, hg⟩ :=
    loop_arc_regular_image C R q hq hp hC s t hst hreg x hx
  exact ⟨_, hn, boundedVariation (hm.1.trans hm.2) hf hr hs
    fun _ hy => (hg _ hy).1.of_le (by simp)⟩

theorem loop_arc_smooth {l : ℝ} (hl : 0 < l)
    (hBV : BoundedVariationOn (fun u : ℝ => (C.extend u : ℂ)) (Icc 0 1))
    (hlen : ∀ x ∈ Icc (0 : ℝ) 1, variationOnFromTo
      (fun u : ℝ => (C.extend u : ℂ)) (Icc 0 1) 0 x = l * x)
    (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      IsActualHorizontalLeafLoop ψ C →
      ∀ s t : unitInterval, s < t → (∀ u ∈ Ioo s t, ψ (C u : ℂ) ≠ 0) →
        ContDiffOn ℝ ∞ (fun u : ℝ => (C.extend u : ℂ)) (Icc (s : ℝ) (t : ℝ)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp _ψ hC s t hst hreg x hx
  obtain ⟨_, _, _, _, ha, hb, hm, hn, hr, hs, hf, hg⟩ :=
    loop_arc_regular_image C R q hq hp hC s t hst hreg x hx
  exact (smooth_of_variation hBV hl hlen ha hb hf hr hs hg x hm).mono_of_mem_nhdsWithin hn


end LowDimensionalTopology.Geometry.Teichmuller.QuadraticArc
