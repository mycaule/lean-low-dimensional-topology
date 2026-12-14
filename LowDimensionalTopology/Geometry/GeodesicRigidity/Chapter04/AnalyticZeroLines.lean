module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Ring

/-! # Affine lines containing zero segments of a real analytic function (`lem:FH-analytic-lines`) -/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.AnalyticZeroLines

local notation "Plane" => ℝ × ℝ

abbrev AffineLine := ℝ ⊕ (ℝ × ℝ)

def linePoint (l : AffineLine) (t : ℝ) : Plane :=
  match l with
  | .inl c => (c, t)
  | .inr v => (t, v.1 * t + v.2)

def HasZeroSegment (W : Set Plane) (g : Plane → ℝ) (l : AffineLine) : Prop :=
  ∃ t : ℝ, ∀ᶠ u in 𝓝 t, linePoint l u ∈ W ∧ g (linePoint l u) = 0

private def isolatedZeros (f : ℝ → ℝ) : Set ℝ :=
  {x | f x = 0 ∧ ∀ᶠ y in 𝓝[≠] x, f y ≠ 0}

private theorem countable_isolatedZeros (f : ℝ → ℝ) : (isolatedZeros f).Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_iff_nhdsNE.mpr
  intro x hx
  apply inf_principal_eq_bot.mpr
  change ∀ᶠ y in 𝓝[≠] x, y ∉ isolatedZeros f
  exact hx.2.mono fun y hy h => hy h.1

theorem countable_zeros_of_analyticOnNhd {I : Set ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f I) (hc : IsPreconnected I) (hn : ∃ y ∈ I, f y ≠ 0) :
    {x ∈ I | f x = 0}.Countable := by
  obtain ⟨y, hy, hn⟩ := hn
  apply (countable_isolatedZeros f).mono
  intro x hx
  refine ⟨hx.2, ((hf x hx.1).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_⟩
  intro he
  exact hn (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx.1 he hy)

private theorem analyticAt_linePoint (l : AffineLine) (t : ℝ) : AnalyticAt ℝ (linePoint l) t := by
  cases l with
  | inl c => exact analyticAt_const.prod analyticAt_id
  | inr v => exact analyticAt_id.prod ((analyticAt_const.mul analyticAt_id).add analyticAt_const)

private theorem two_rationals {S : Set ℝ} {s : ℝ} (h : S ∈ 𝓝 s) :
    ∃ q r : ℚ, (q : ℝ) < (r : ℝ) ∧ (q : ℝ) ∈ S ∧ (r : ℝ) ∈ S := by
  obtain ⟨l, u, ⟨hl, hu⟩, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨q, hlq, hqs⟩ := exists_rat_btwn hl
  obtain ⟨r, hsr, hru⟩ := exists_rat_btwn hu
  exact ⟨q, r, hqs.trans hsr, hI ⟨hlq, hqs.trans hu⟩, hI ⟨hl.trans hsr, hru⟩⟩

private def graphThrough (p q : Plane) : ℝ × ℝ :=
  let m := (q.2 - p.2) / (q.1 - p.1)
  (m, p.2 - m * p.1)

private theorem graphThrough_linePoint (v : ℝ × ℝ) {q r : ℝ} (h : q < r) :
    graphThrough (linePoint (.inr v) q) (linePoint (.inr v) r) = v := by
  have hm : (v.1 * r + v.2 - (v.1 * q + v.2)) / (r - q) = v.1 :=
    (div_eq_iff (sub_ne_zero.mpr h.ne')).mpr (by ring)
  apply Prod.ext
  · exact hm
  · change v.1 * q + v.2 - ((v.1 * r + v.2 - (v.1 * q + v.2)) / (r - q)) * q = v.2
    rw [hm]
    ring

theorem countable_graph_zero_segments {W : Set Plane} {g : Plane → ℝ} (hW : IsOpen W)
    (hc : IsPreconnected W) (hg : AnalyticOnNhd ℝ g W) (hn : ∃ p ∈ W, g p ≠ 0) :
    {v : ℝ × ℝ | HasZeroSegment W g (.inr v)}.Countable := by
  let S : Set Plane := ⋃ q : ℚ, (fun y : ℝ => ((q : ℝ), y)) '' isolatedZeros (fun y => g (q, y))
  have hS : S.Countable :=
    countable_iUnion fun q : ℚ => (countable_isolatedZeros (fun y => g (q, y))).image _
  apply (hS.image2 hS graphThrough).mono
  intro v hv
  obtain ⟨t, ht⟩ := hv
  let y (u : ℝ) := v.1 * u + v.2
  have hpoint : (t, y t) ∈ W := ht.self_of_nhds.1
  obtain ⟨radius, hr, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hpoint)
  let J := ball (y t) radius
  have hrect {u w : ℝ} (hu : u ∈ ball t radius) (hw : w ∈ J) : (u, w) ∈ W := by
    apply hball
    rw [← ball_prod_same]
    exact ⟨hu, hw⟩
  have hy : Continuous y := (continuous_const.mul continuous_id).add continuous_const
  have ht' : {u : ℝ | u ∈ ball t radius ∧ y u ∈ J ∧ g (u, y u) = 0} ∈ 𝓝 t := by
    have hJ : y ⁻¹' J ∈ 𝓝 t := hy.continuousAt.preimage_mem_nhds (ball_mem_nhds (y t) hr)
    filter_upwards [ball_mem_nhds t hr, hJ, ht] with u hu huJ hzero
    exact ⟨hu, huJ, hzero.2⟩
  obtain ⟨lo, hi, hIt, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht'
  have hnonzero : ∃ z ∈ Ioo lo hi ×ˢ J, g z ≠ 0 := by
    by_contra he
    have hz : g =ᶠ[𝓝 (t, y t)] 0 := by
      have hbox : (Ioo lo hi ×ˢ J : Set Plane) ∈ 𝓝 (t, y t) :=
        (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨hIt, Metric.mem_ball_self hr⟩
      filter_upwards [hbox] with z hzin
      change g z = 0
      by_contra h
      exact he ⟨z, hzin, h⟩
    obtain ⟨z, hzin, hnz⟩ := hn
    exact hnz (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hpoint hz hzin)
  obtain ⟨⟨s, k⟩, hsk, hgsk⟩ := hnonzero
  have hgs : ContinuousAt (fun u : ℝ => g (u, k)) s :=
    (hg (s, k) (hrect (hI hsk.1).1 hsk.2)).continuousAt.comp (f := fun u : ℝ => (u, k))
      (continuousAt_id.prodMk continuousAt_const)
  have hnear : {u : ℝ | u ∈ Ioo lo hi ∧ g (u, k) ≠ 0} ∈ 𝓝 s :=
    inter_mem (isOpen_Ioo.mem_nhds hsk.1) (hgs.eventually_ne hgsk)
  have hprobe (q : ℚ) (hq : (q : ℝ) ∈ Ioo lo hi ∧ g (q, k) ≠ 0) :
      linePoint (.inr v) q ∈ S := by
    obtain ⟨hqX, hqY, hqzero⟩ := hI hq.1
    have hslice : AnalyticOnNhd ℝ (fun w : ℝ => g (q, w)) J :=
      fun w hw => (hg _ (hrect hqX hw)).comp (analyticAt_const.prod analyticAt_id)
    refine mem_iUnion.mpr ⟨q, y q, ⟨hqzero, ?_⟩, rfl⟩
    apply ((hslice (y q) hqY).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    intro hzero
    exact hq.2 (hslice.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (Metric.isPreconnected_ball (x := y t) (r := radius)) hqY hzero hsk.2)
  obtain ⟨q, r, hqr, hq, hrr⟩ := two_rationals hnear
  exact mem_image2.mpr ⟨_, hprobe q hq, _, hprobe r hrr, graphThrough_linePoint v hqr⟩

theorem countable_zero_segment_lines {W : Set Plane} {g : Plane → ℝ} (hW : IsOpen W)
    (hc : IsPreconnected W) (hg : AnalyticOnNhd ℝ g W) (hn : ∃ p ∈ W, g p ≠ 0) :
    {l : AffineLine | HasZeroSegment W g l}.Countable := by
  have hgraph := countable_graph_zero_segments hW hc hg hn
  let W' : Set Plane := Prod.swap ⁻¹' W
  let g' (p : Plane) := g p.swap
  have hW' : IsOpen W' := hW.preimage continuous_swap
  have hc' : IsPreconnected W' := (Homeomorph.prodComm ℝ ℝ).isPreconnected_preimage.mpr hc
  have hg' : AnalyticOnNhd ℝ g' W' :=
    fun p hp => (hg p.swap hp).comp (analyticAt_snd.prod analyticAt_fst)
  have hn' : ∃ p ∈ W', g' p ≠ 0 := by
    obtain ⟨p, hp, hgp⟩ := hn
    exact ⟨p.swap, hp, hgp⟩
  have hsw := countable_graph_zero_segments hW' hc' hg' hn'
  have hv : {c : ℝ | HasZeroSegment W g (.inl c)}.Countable := by
    have hinj : Injective (fun c : ℝ => ((0 : ℝ), c)) := fun _ _ h => congrArg Prod.snd h
    apply (hsw.preimage hinj).mono
    intro c hc
    obtain ⟨t, ht⟩ := hc
    refine ⟨t, ht.mono fun u hu => ?_⟩
    simpa [linePoint, W', g'] using hu
  apply ((hv.image (Sum.inl : ℝ → AffineLine)).union (hgraph.image (Sum.inr : Plane → AffineLine))).mono
  rintro (c | v) h
  · exact Or.inl ⟨c, h, rfl⟩
  · exact Or.inr ⟨v, h, rfl⟩

theorem countable_line_intersection_of_no_zero_segment {W : Set Plane} {g : Plane → ℝ}
    (hW : IsOpen W) (hg : AnalyticOnNhd ℝ g W) {l : AffineLine} (hn : ¬ HasZeroSegment W g l) :
    (range (linePoint l) ∩ {p ∈ W | g p = 0}).Countable := by
  let f (t : ℝ) := g (linePoint l t)
  apply ((countable_isolatedZeros f).image (linePoint l)).mono
  rintro p ⟨⟨t, rfl⟩, hp, hzero⟩
  have hline := analyticAt_linePoint l t
  have hnear : ∀ᶠ u in 𝓝 t, linePoint l u ∈ W := hline.continuousAt (hW.mem_nhds hp)
  refine ⟨t, ⟨hzero, (((hg _ hp).comp hline).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_⟩, rfl⟩
  intro h
  exact hn ⟨t, hnear.and h⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.AnalyticZeroLines
