module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalAnalyticSquare
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalAnalyticSlopes
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalScalarEndomorphism

@[expose] public section
noncomputable section

open Set

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

theorem two_rationals_in_open {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ s t : ℚ, (s : ℝ) ∈ U ∧ (t : ℝ) ∈ U ∧ (s : ℝ) < t := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
  obtain ⟨s, hls, hsx⟩ := exists_rat_btwn hlu.1
  obtain ⟨t, hxt, htu⟩ := exists_rat_btwn hlu.2
  exact ⟨s, t, hsub ⟨hls, hsx.trans hlu.2⟩, hsub ⟨hlu.1.trans hxt, htu⟩, hsx.trans hxt⟩

/-- The second analytic-branch argument in `thm:inversion-rigidity` covers the inverse map. -/
theorem analytic_inverse_cover (B : ℝ →+ ℝ) (hB : Function.Injective B)
    (hsquare : AnalyticGraphCover B (fun x : ℝ ↦ B (x ^ 2)))
    (hscalar : ∀ a : ℝ,
      (range ((B.comp (AddMonoidHom.mulLeft a)) - (AddMonoidHom.mulLeft a).comp B)).Countable) :
    AnalyticGraphCover B (fun x : ℝ ↦ x) := by
  classical
  obtain ⟨C, hC, hcov⟩ := hsquare
  let : Countable C := hC.to_subtype
  let X (b : C) := {y : ℝ | ∃ x, B x = y ∧ y ∈ b.1.domain ∧ b.1.map y = B (x ^ 2)}
  have hUC : range B ⊆ ⋃ b, X b := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨b, hb, hxb, he⟩ := hcov x
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, x, rfl, hxb, he⟩
  have hU : ¬ (range B).Countable := by
    intro hc
    apply Set.not_countable_univ (countable_of_injective_of_countable_image hB.injOn ?_)
    simpa only [image_univ] using hc
  obtain ⟨b, hb⟩ := exists_not_countable_inter_of_subset_iUnion hU hUC
  have hX : ¬ (X b).Countable := fun hc ↦ hb (hc.mono inter_subset_right)
  have rows (a : ℝ) : ∃ i : C, ∃ s t : ℚ,
      (s : ℝ) ∈ translationDomain b.1 i.1 (B a) ∧
      (t : ℝ) ∈ translationDomain b.1 i.1 (B a) ∧ (s : ℝ) < t ∧
      i.1.map ((t : ℝ) + B a) - i.1.map ((s : ℝ) + B a) - b.1.map t + b.1.map s =
        2 * a * ((t : ℝ) - s) := by
    let E := (B.comp (AddMonoidHom.mulLeft a)) - (AddMonoidHom.mulLeft a).comp B
    let R := range E
    let : Countable R := (hscalar a).to_subtype
    let Y (k : C × R) := {y ∈ X b | ∃ x, B x = y ∧ E x = k.2.1 ∧
      y + B a ∈ k.1.1.domain ∧ k.1.1.map (y + B a) = B ((x + a) ^ 2)}
    have hcover : X b ⊆ ⋃ k, Y k := by
      intro y hy
      obtain ⟨x, hxy, hxb, hbe⟩ := hy
      obtain ⟨i, hi, hxi, he⟩ := hcov (x + a)
      rw [map_add, hxy] at hxi he
      exact mem_iUnion.mpr ⟨(⟨i, hi⟩, ⟨E x, mem_range_self _⟩),
        ⟨x, hxy, hxb, hbe⟩, x, hxy, rfl, hxi, he⟩
    obtain ⟨k, hk⟩ := exists_not_countable_inter_of_subset_iUnion hX hcover
    have hY : ¬ (Y k).Countable := fun hc ↦ hk (hc.mono inter_subset_right)
    have hYD : Y k ⊆ translationDomain b.1 k.1.1 (B a) := by
      rintro y ⟨hy, x, hxy, _, hmem, _⟩
      obtain ⟨z, hz, hzb, _⟩ := hy
      exact ⟨hzb, hmem⟩
    let d := 2 * k.2.1 + B (a ^ 2)
    have heq : EqOn (fun z ↦ k.1.1.map (z + B a) - b.1.map z)
        (fun z ↦ 2 * a * z + d) (translationDomain b.1 k.1.1 (B a)) := by
      apply analytic_eqOn_of_uncountable (I := translationDomain b.1 k.1.1 (B a))
        (fun z hz ↦ ((k.1.1.analytic _ hz.2).comp (f := fun z : ℝ ↦ z + B a)
          (analyticAt_id.add analyticAt_const)).sub (b.1.analytic z hz.1))
        (fun _ _ ↦ (analyticAt_const.mul analyticAt_id).add analyticAt_const)
        (translationDomain_convex b.1 k.1.1 (B a)).isPreconnected
      intro hc
      apply hY (hc.mono ?_)
      rintro y ⟨hy, x, hxy, hEx, hmem, he⟩
      obtain ⟨z, hz, hzb, hbz⟩ := hy
      have hzx : z = x := hB (hz.trans hxy.symm)
      subst z
      refine ⟨hYD ⟨⟨x, hxy, hzb, hbz⟩, x, hxy, hEx, hmem, he⟩, ?_⟩
      change k.1.1.map (y + B a) - b.1.map y = 2 * a * y + d
      rw [he, hbz, ← hxy]
      have hpoly : (x + a) ^ 2 = x ^ 2 + a ^ 2 + (a * x + a * x) := by ring
      rw [hpoly, map_add, map_add, map_add]
      change B (a * x) - a * B x = k.2.1 at hEx
      dsimp only [d]
      linarith only [hEx]
    have hYn : (Y k).Nonempty := by
      by_contra hn
      exact hY ((not_nonempty_iff_eq_empty.mp hn) ▸ countable_empty)
    obtain ⟨s, t, hs, ht, hst⟩ := two_rationals_in_open
      (translationDomain_open b.1 k.1.1 (B a)) (hYn.mono hYD)
    refine ⟨k.1, s, t, hs, ht, hst, ?_⟩
    linarith only [heq hs, heq ht]
  let V (k : C × ℚ × ℚ) := {u : ℝ | (k.2.1 : ℝ) + u ∈ k.1.1.domain ∧
    (k.2.2 : ℝ) + u ∈ k.1.1.domain}
  let r (k : C × ℚ × ℚ) (u : ℝ) :=
    (k.1.1.map ((k.2.2 : ℝ) + u) - k.1.1.map ((k.2.1 : ℝ) + u) -
      b.1.map k.2.2 + b.1.map k.2.1) / (2 * ((k.2.2 : ℝ) - k.2.1))
  apply AnalyticGraphCover.of_family V r
  · intro k
    exact (isOpen_Ioo.preimage (continuous_const.add continuous_id)).inter
      (isOpen_Ioo.preimage (continuous_const.add continuous_id))
  · intro k u hu
    exact ((((k.1.1.analytic _ hu.2).comp (f := fun u : ℝ ↦ (k.2.2 : ℝ) + u)
      (analyticAt_const.add analyticAt_id)).sub
      ((k.1.1.analytic _ hu.1).comp (f := fun u : ℝ ↦ (k.2.1 : ℝ) + u)
        (analyticAt_const.add analyticAt_id))).sub analyticAt_const).add analyticAt_const
      |>.div_const
  · intro a
    obtain ⟨i, s, t, hs, ht, hst, he⟩ := rows a
    refine ⟨(i, s, t), ⟨hs.2, ht.2⟩, ?_⟩
    dsimp only [r]
    rw [he]
    apply (div_eq_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hst.ne'))).mpr
    ring

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
