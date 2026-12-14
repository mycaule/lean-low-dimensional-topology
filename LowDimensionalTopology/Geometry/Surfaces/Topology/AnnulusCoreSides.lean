/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.AnnulusCoreCoordinates

/-! An actual annular chart with an open image around a common core
occupies both sides of that core. Its two connected half annuli therefore
lie on opposite sides in the second annular height coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Every neighbourhood of an interior interval point contains a point
on each of its two actual interval sides. -/
theorem exists_unitInterval_sides_in_nhds (b : I)
    (hb : 0 < (b : ℝ) ∧ (b : ℝ) < 1) {V : Set I} (hV : V ∈ 𝓝 b) :
    ∃ u v : I, u < b ∧ b < v ∧ u ∈ V ∧ v ∈ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let δ := min (ε / 2) (min (b : ℝ) (1 - (b : ℝ)) / 2)
  have hd : 0 < δ := lt_min (by positivity)
    (div_pos (lt_min hb.1 (sub_pos.mpr hb.2)) (by norm_num))
  have hdε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdb : δ ≤ (b : ℝ) / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hd1 : δ ≤ (1 - (b : ℝ)) / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  let u : I := ⟨(b : ℝ) - δ, by constructor <;> linarith [b.property.1, b.property.2]⟩
  let v : I := ⟨(b : ℝ) + δ, by constructor <;> linarith [b.property.1, b.property.2]⟩
  refine ⟨u, v, ?_, ?_, hball ?_, hball ?_⟩
  · change (b : ℝ) - δ < (b : ℝ)
    linarith
  · change (b : ℝ) < (b : ℝ) + δ
    linarith
  · change dist ((b : ℝ) - δ) (b : ℝ) < ε
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
    exact hdε
  · change dist ((b : ℝ) + δ) (b : ℝ) < ε
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
    exact hdε

/-- The two source half annuli map to the two opposite target core sides;
the sign is constructed from connectedness and the actual open core image. -/
theorem annulus_common_core_opposite_sides
    (k : C(Circle × I, Circle × I)) (hk : Function.Injective k) (a b : I)
    (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hb : 0 < (b : ℝ) ∧ (b : ℝ) < 1)
    (ho : IsOpen (k '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hcore : range (fun s => k (s, a)) = range (fun s : Circle => (s, b))) :
    ((∀ p, p.2 < a → ((k p).2 : ℝ) < (b : ℝ)) ∧
      (∀ p, a < p.2 → (b : ℝ) < ((k p).2 : ℝ))) ∨
    ((∀ p, p.2 < a → (b : ℝ) < ((k p).2 : ℝ)) ∧
      (∀ p, a < p.2 → ((k p).2 : ℝ) < (b : ℝ))) := by
  let f : Circle × I → ℝ := fun p => ((k p).2 : ℝ)
  have hf : Continuous f := by fun_prop
  have hlevel := annulus_core_height_iff k hk a b hcore
  have hcoreW : ((1 : Circle), b) ∈ k '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
    have hm : ((1 : Circle), b) ∈ range (fun s => k (s, a)) :=
      hcore.symm ▸ mem_range_self (1 : Circle)
    obtain ⟨s, hs⟩ := hm
    exact ⟨(s, a), ha, hs⟩
  have hV : {u : I | ((1 : Circle), u) ∈
      k '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}} ∈ 𝓝 b :=
    (ho.preimage (continuous_const.prodMk continuous_id)).mem_nhds hcoreW
  obtain ⟨u, v, hub, hbv, hu, hv⟩ := exists_unitInterval_sides_in_nhds b hb hV
  change (u : ℝ) < (b : ℝ) at hub
  change (b : ℝ) < (v : ℝ) at hbv
  obtain ⟨p, _hpinterior, hp⟩ := hu
  obtain ⟨q, _hqinterior, hq⟩ := hv
  have hfp : f p < (b : ℝ) := by simpa only [f, hp] using hub
  have hfq : (b : ℝ) < f q := by simpa only [f, hq] using hbv
  have hlo : IsPreconnected {p : Circle × I | p.2 < a} := by
    convert (isPreconnected_univ : IsPreconnected (univ : Set Circle)).prod
      (isPreconnected_Iio (a := a)) using 1
    ext p
    simp
  have hhi : IsPreconnected {p : Circle × I | a < p.2} := by
    convert (isPreconnected_univ : IsPreconnected (univ : Set Circle)).prod
      (isPreconnected_Ioi (a := a)) using 1
    ext p
    simp
  have hnlo : ∀ p ∈ {p : Circle × I | p.2 < a}, f p ≠ (b : ℝ) := by
    intro p hp h
    exact (ne_of_lt hp) ((hlevel p).mp (Subtype.ext h))
  have hnhi : ∀ p ∈ {p : Circle × I | a < p.2}, f p ≠ (b : ℝ) := by
    intro p hp h
    exact (ne_of_gt hp) ((hlevel p).mp (Subtype.ext h))
  rcases hlo.mapsTo_Ioi_or_Iio hf.continuousOn hnlo with hlowUp | hlowDown
  · right
    refine ⟨hlowUp, ?_⟩
    have hpa : a < p.2 := by
      rcases lt_trichotomy p.2 a with h | h | h
      · exact False.elim (not_lt_of_ge (hlowUp h).le hfp)
      · have hpb := (hlevel p).mpr h
        have he : f p = (b : ℝ) := congrArg Subtype.val hpb
        exact False.elim (not_lt_of_ge he.ge hfp)
      · exact h
    intro z hz
    exact hhi.gt_of_ne hf.continuousOn hnhi ⟨p, hpa, hfp⟩ hz
  · left
    refine ⟨hlowDown, ?_⟩
    have hqa : a < q.2 := by
      rcases lt_trichotomy q.2 a with h | h | h
      · exact False.elim (not_lt_of_ge (hlowDown h).le hfq)
      · have hqb := (hlevel q).mpr h
        have he : f q = (b : ℝ) := congrArg Subtype.val hqb
        exact False.elim (not_lt_of_ge he.le hfq)
      · exact h
    intro z hz
    exact hhi.lt_of_ne hf.continuousOn hnhi ⟨q, hqa, hfq⟩ hz

end LowDimensionalTopology.Geometry.Surfaces
