module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter04.AnalyticZeroLines

/-! # Countable analytic sections on the space of lines in `lem:FH-straight-restrictions` -/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.StraightRestrictions

open AnalyticZeroLines

local notation "Params" => ℝ × ℝ

def dual (a : Params) : Params := (-a.1, a.2)

private theorem dual_injective : Injective dual := by
  intro a b h
  have hs : (dual a).2 = (dual b).2 := congrArg Prod.snd h
  exact Prod.ext (neg_inj.mp (congrArg Prod.fst h)) hs

theorem mem_dual_of_mem_line {a v : Params} (h : a ∈ range (linePoint (.inr v))) :
    v ∈ range (linePoint (.inr (dual a))) := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨v.1, Prod.ext rfl ?_⟩
  change -t * v.1 + (v.1 * t + v.2) = v.2
  ring

def HasZeroSection (D : Set (Params × ℝ)) (k : Params × ℝ → ℝ) (v : Params) : Prop :=
  ∃ t : ℝ, (v, t) ∈ D ∧ ∀ᶠ u in 𝓝 t, k (v, u) = 0

theorem countable_centers_of_analytic_sections {D : Set (Params × ℝ)} {k : Params × ℝ → ℝ}
    (hD : IsOpen D) (hk : AnalyticOnNhd ℝ k D) (hn : ∀ z ∈ D, ¬ k =ᶠ[𝓝 z] 0) :
    ∃ E : Set Params, E.Countable ∧ ∀ a ∉ E,
      {v : Params | a ∈ range (linePoint (.inr v)) ∧ HasZeroSection D k v}.Countable := by
  classical
  have box (i : D) : ∃ r > 0, ball i.1 r ⊆ D ∧ ∃ w ∈ ball i.1 r, k w ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds i.2)
    refine ⟨r, hr, hball, ?_⟩
    by_contra he
    apply hn i.1 i.2
    filter_upwards [ball_mem_nhds i.1 hr] with w hw
    change k w = 0
    by_contra hkw
    exact he ⟨w, hw, hkw⟩
  choose r hr hbox w hw hkw using box
  let B (i : D) := ball i.1.1 (r i)
  let I (i : D) := ball i.1.2 (r i)
  let g (i : D) (v : Params) := k (v, (w i).2)
  have mem_box (i : D) (v : Params) (t : ℝ) :
      (v, t) ∈ ball i.1 (r i) ↔ v ∈ B i ∧ t ∈ I i := by
    rw [← ball_prod_same i.1.1 i.1.2 (r i)]; rfl
  have hB (i : D) : IsOpen (B i) := Metric.isOpen_ball
  have hc (i : D) : IsPreconnected (B i) := Metric.isPreconnected_ball
  have hwi (i : D) := (mem_box i (w i).1 (w i).2).mp (hw i)
  have hg (i : D) : AnalyticOnNhd ℝ (g i) (B i) := by
    intro v hv
    have hd := hbox i ((mem_box i v (w i).2).mpr ⟨hv, (hwi i).2⟩)
    exact (hk (v, (w i).2) hd).comp (f := fun z : Params => (z, (w i).2))
      (analyticAt_id.prod analyticAt_const)
  have hng (i : D) : ∃ v ∈ B i, g i v ≠ 0 := ⟨(w i).1, (hwi i).1, hkw i⟩
  have hcover : D ⊆ ⋃ i : D, ball i.1 (r i) := fun z hz =>
    mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr ⟨z, hz⟩)⟩
  obtain ⟨S, hS, hcoverS⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover
    (fun i : D => ball i.1 (r i)) (fun _ => Metric.isOpen_ball) hcover
  let bad (i : D) : Set Params := dual ⁻¹' {v : Params | HasZeroSegment (B i) (g i) (.inr v)}
  have hbad (i : D) : (bad i).Countable :=
    (countable_graph_zero_segments (hB i) (hc i) (hg i) (hng i)).preimage dual_injective
  refine ⟨⋃ i ∈ S, bad i, hS.biUnion (fun i _ => hbad i), ?_⟩
  intro a ha
  have hcount (i : D) (hi : i ∈ S) :
      (range (linePoint (.inr (dual a))) ∩ {v ∈ B i | g i v = 0}).Countable := by
    apply countable_line_intersection_of_no_zero_segment (hB i) (hg i)
    exact fun he => ha (mem_iUnion₂.mpr ⟨i, hi, he⟩)
  apply (hS.biUnion hcount).mono
  rintro v ⟨hline, t, ht, hzero⟩
  obtain ⟨i, hi, htbox⟩ := mem_iUnion₂.mp (hcoverS ht)
  obtain ⟨hvB, htI⟩ := (mem_box i v t).mp htbox
  have hslice : AnalyticOnNhd ℝ (fun u => k (v, u)) (I i) := by
    intro u hu
    exact (hk _ (hbox i ((mem_box i v u).mpr ⟨hvB, hu⟩))).comp (analyticAt_const.prod analyticAt_id)
  have hvzero : g i v = 0 := hslice.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    Metric.isPreconnected_ball htI hzero (hwi i).2
  exact mem_iUnion₂.mpr ⟨i, hi, mem_dual_of_mem_line hline, hvB, hvzero⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.StraightRestrictions
