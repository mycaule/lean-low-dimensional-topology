/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic

/-!
# Fibers of a finite minimum of the original quadratic length

The existing radial exit estimate separates distinct endpoints. The existing
splice construction shows that every subarc of a finite all-path minimum also
minimizes. A repeated endpoint therefore forces a constant interval, and a
minimum with no pauses is injective. No metric-space structure is installed.

The splice estimate and finite-length cancellation are adapted from
Wu Xiaobin's Li-Zhong-QC-formalization, `s25i_splice` and
`shortest_isPhiGeodesicRS` in `LiZhongQC/Ch07/S25_QuadraticDifferentials.lean`,
fixed commit 1c0d5473c020b66ed5106331a38a61536760b9b2 (Apache-2.0).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology Manifold ContDiff ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

private theorem quadratic_splice_length_le {q : S → ℂ → ℂ} {a b : S}
    (γ : Path a b) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (σ : Path (γ.extend s) (γ.extend t)) :
    ∃ γ' : Path a b, phiLengthPath q γ' ≤
      phiLengthOn q γ 0 s + phiLengthPath q σ + phiLengthOn q γ t 1 := by
  classical
  obtain ⟨γ', hγ'⟩ := s25i_splice_path γ hs hst ht σ
  refine ⟨γ', ?_⟩
  have hts : 0 < t - s := sub_pos.2 hst
  have hs1 : s ≤ 1 := hst.le.trans ht
  have e1 : phiLengthOn q γ' 0 s ≤ phiLengthOn q γ 0 s := by
    have := s25i_transport (q := q) γ γ' (l := 1) (m := 0) (x := 0) (y := s)
      one_pos hs (fun u hu => by
        rw [hγ' u hu.1 (hu.2.trans hs1), ite_eq_left hu.2]
        simp)
    simpa using this
  have e2 : phiLengthOn q γ' s t ≤ phiLengthPath q σ := by
    have := s25i_transport (q := q) σ γ' (l := 1 / (t - s)) (m := -s / (t - s))
      (x := s) (y := t) (one_div_pos.2 hts) hst.le (fun u hu => by
        rw [hγ' u (hs.trans hu.1) (hu.2.trans ht)]
        by_cases hus : u ≤ s
        · have hu' : u = s := le_antisymm hus hu.1
          subst hu'
          rw [ite_eq_left hus]
          have : 1 / (t - u) * u + -u / (t - u) = 0 := by field_simp; ring
          rw [this]
          exact (Path.extend_zero σ).symm
        · rw [ite_eq_right hus, ite_eq_left hu.2]
          congr 1
          field_simp
          ring)
    have h0 : 1 / (t - s) * s + -s / (t - s) = 0 := by field_simp; ring
    have h1 : 1 / (t - s) * t + -s / (t - s) = 1 := by field_simp; ring
    rw [h0, h1] at this
    exact this
  have e3 : phiLengthOn q γ' t 1 ≤ phiLengthOn q γ t 1 := by
    have := s25i_transport (q := q) γ γ' (l := 1) (m := 0) (x := t) (y := 1)
      one_pos ht (fun u hu => by
        rw [hγ' u ((hs.trans hst.le).trans hu.1) hu.2,
          ite_eq_right (not_le.2 (hst.trans_le hu.1))]
        by_cases hut : u ≤ t
        · have hu' : u = t := le_antisymm hut hu.1
          subst hu'
          rw [ite_eq_left hut, div_self hts.ne']
          simp
        · rw [ite_eq_right hut]
          simp)
    simpa using this
  have hsplit1 := s25i_split_le (q := q) γ' (x := 0) (y := s) (z := 1) hs hs1
  have hsplit2 := s25i_split_le (q := q) γ' (x := s) (y := t) (z := 1) hst.le ht
  unfold phiLengthPath
  calc
    phiLengthOn q γ' 0 1 ≤ phiLengthOn q γ' 0 s + phiLengthOn q γ' s 1 := hsplit1
    _ ≤ phiLengthOn q γ' 0 s + (phiLengthOn q γ' s t + phiLengthOn q γ' t 1) := by
      gcongr
    _ ≤ phiLengthOn q γ 0 s + (phiLengthPath q σ + phiLengthOn q γ t 1) := by
      gcongr
    _ = phiLengthOn q γ 0 s + phiLengthPath q σ + phiLengthOn q γ t 1 := by ring

/-- Every increasing subinterval of a finite all-path minimum realizes the
original quadratic distance between its actual endpoint values. -/
theorem quadratic_finite_minimum_subarc {q : S → ℂ → ℂ} {a b : S}
    (γ : Path a b) (hfinite : phiLengthPath q γ < ⊤)
    (hmin : ∀ η : Path a b, phiLengthPath q γ ≤ phiLengthPath q η)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    phiLengthOn q γ s t = phiDistRS q (γ.extend s) (γ.extend t) := by
  apply le_antisymm
  · refine le_iInf fun σ => ?_
    obtain ⟨γ', hγ'l⟩ := quadratic_splice_length_le (q := q) γ hs hst ht σ
    have hparts : phiLengthOn q γ 0 s + phiLengthOn q γ s t +
        phiLengthOn q γ t 1 ≤ phiLengthPath q γ := by
      have e1 := s25i_split_ge (q := q) γ (x := 0) (y := s) (z := t) hs hst.le
      have e2 := s25i_split_ge (q := q) γ (x := 0) (y := t) (z := 1)
        (hs.trans hst.le) ht
      exact (add_le_add_left e1 _).trans e2
    have hA : phiLengthOn q γ 0 s + phiLengthOn q γ t 1 ≠ ⊤ := by
      refine ne_top_of_le_ne_top hfinite.ne ?_
      calc
        phiLengthOn q γ 0 s + phiLengthOn q γ t 1 ≤
            phiLengthOn q γ 0 s + phiLengthOn q γ s t + phiLengthOn q γ t 1 := by
          rw [add_right_comm]
          exact le_self_add
        _ ≤ _ := hparts
    refine (ENNReal.add_le_add_iff_right hA).1 ?_
    calc
      phiLengthOn q γ s t + (phiLengthOn q γ 0 s + phiLengthOn q γ t 1) =
          phiLengthOn q γ 0 s + phiLengthOn q γ s t + phiLengthOn q γ t 1 := by ring
      _ ≤ phiLengthOn q γ 0 s + phiLengthPath q σ + phiLengthOn q γ t 1 :=
        hparts.trans ((hmin γ').trans hγ'l)
      _ = phiLengthPath q σ + (phiLengthOn q γ 0 s + phiLengthOn q γ t 1) := by ring
  · obtain ⟨β, _, hβ⟩ := s25i_subpath_length (q := q) γ hs hst ht
    exact (iInf_le _ β).trans hβ

private theorem quadratic_distance_pos [T2Space S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ) ω S] {q : S → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hne : q ≠ 0) {a b : S} (hab : a ≠ b) :
    0 < phiDistRS q a b := by
  obtain ⟨U, K, ε, _, haU, hUK, hK, hKV, hε, _, hexit⟩ :=
    s25s_radial_compact_shrink hq hne a (compl_singleton_mem_nhds hab)
  refine hε.trans_le (le_iInf fun γ => ?_)
  have ha : γ.extend 0 ∈ U := by simpa only [Path.extend_zero] using haU
  obtain ⟨t, ht0, ht1, htrace, hend⟩ :=
    s25s_first_exit γ K hK.isClosed (s := 0) le_rfl zero_lt_one (hUK ha)
  have hfront : γ.extend t ∈ frontier K := by
    rcases hend with he | he
    · have htK : γ.extend t ∈ K := htrace ⟨t, ⟨ht0.le, le_rfl⟩, rfl⟩
      rw [he, Path.extend_one] at htK
      have hbb : b ≠ b := hKV htK
      exact (hbb rfl).elim
    · exact he
  have hbound := hexit γ le_rfl ht0 ht1 ha htrace hfront
  exact hbound.trans (le_self_add.trans
    (s25i_split_ge (q := q) γ (x := 0) (y := t) (z := 1) ht0.le ht1))

/-- Fibers of a finite actual minimum are intervals: a repeated value
forces the original path to be constant between the two given times. -/
theorem quadratic_finite_minimum_interval_fibers [T2Space S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ) ω S] {q : S → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hne : q ≠ 0) {a b : S}
    (γ : Path a b) (hfinite : phiLengthPath q γ < ⊤)
    (hmin : ∀ η : Path a b, phiLengthPath q γ ≤ phiLengthPath q η)
    (s t : unitInterval) (hst : s < t) (heq : γ s = γ t) :
    ∀ u ∈ Icc s t, γ u = γ s := by
  have hdiag : phiDistRS q (γ t) (γ t) = 0 := by
    obtain ⟨U, hU, _, C, _, hupper⟩ := s25s_chart_upper hq (γ t)
    have htU : γ t ∈ U := mem_of_mem_nhds hU
    apply le_antisymm
    · simpa only [dist_self, mul_zero, ENNReal.ofReal_zero] using
        hupper (γ t) htU (γ t) htU
    · exact zero_le
  have hzero : phiLengthOn q γ (s : ℝ) (t : ℝ) = 0 := by
    rw [quadratic_finite_minimum_subarc γ hfinite hmin s.property.1 hst t.property.2,
      γ.extend_apply s.property, γ.extend_apply t.property, heq]
    exact hdiag
  intro u hu
  rcases hu.1.eq_or_lt with hus | hsu
  · exact congrArg γ hus.symm
  · by_contra hneus
    have hpos := quadratic_distance_pos hq hne (Ne.symm hneus)
    have hlength : phiLengthOn q γ (s : ℝ) (u : ℝ) ≤
        phiLengthOn q γ (s : ℝ) (t : ℝ) :=
      le_self_add.trans (s25i_split_ge (q := q) γ (x := (s : ℝ))
        (y := (u : ℝ)) (z := (t : ℝ)) hsu.le hu.2)
    rw [quadratic_finite_minimum_subarc γ hfinite hmin s.property.1 hsu u.property.2,
      γ.extend_apply s.property, γ.extend_apply u.property, hzero] at hlength
    exact (not_le_of_gt hpos) hlength

/-- A finite all-path minimum of a nonzero quadratic differential is
injective when its actual clock has no pauses. -/
theorem quadratic_finite_nonpausing_minimum_injective [T2Space S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ) ω S] {q : S → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hne : q ≠ 0) {a b : S}
    (γ : Path a b) (hfinite : phiLengthPath q γ < ⊤)
    (hmin : ∀ η : Path a b, phiLengthPath q γ ≤ phiLengthPath q η)
    (hclock : NativePathHasNoPause γ) : Function.Injective γ := by
  intro s t heq
  by_contra hneST
  rcases lt_or_gt_of_ne hneST with hst | hts
  · obtain ⟨u, hu, hneus⟩ := hclock s t hst
    exact hneus (quadratic_finite_minimum_interval_fibers hq hne γ hfinite hmin
      s t hst heq u hu)
  · obtain ⟨u, hu, hneut⟩ := hclock t s hts
    exact hneut (quadratic_finite_minimum_interval_fibers hq hne γ hfinite hmin
      t s hts heq.symm u hu)

end LowDimensionalTopology.Geometry.Teichmuller
