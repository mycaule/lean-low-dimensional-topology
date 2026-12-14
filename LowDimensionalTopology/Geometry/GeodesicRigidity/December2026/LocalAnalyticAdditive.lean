module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalAnalyticTranslation

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

/-- `lem:additive-analytic`: analytic branches determine one slope modulo a countable range. -/
theorem analytic_additive_rigidity (U : AddSubgroup ℝ) (hU : ¬ (U : Set ℝ).Countable)
    (f : ℝ → ℝ) (hadd : ∀ x ∈ U, ∀ y ∈ U, f (x + y) = f x + f y)
    (hcover : AnalyticGraphCover (fun u : U ↦ (u : ℝ)) (fun u ↦ f u)) :
    ∃ slope : ℝ, ((fun x ↦ f x - slope * x) '' (U : Set ℝ)).Countable := by
  classical
  obtain ⟨C, hC, hcov⟩ := hcover
  let : Countable C := hC.to_subtype
  let X (b : C) := {x ∈ (U : Set ℝ) | x ∈ b.1.domain ∧ b.1.map x = f x}
  have hUC : (U : Set ℝ) ⊆ ⋃ b : C, X b := by
    intro x hx
    obtain ⟨b, hb, hxb, he⟩ := hcov ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hx, hxb, he⟩
  obtain ⟨b, hb⟩ := exists_not_countable_inter_of_subset_iUnion hU hUC
  have hX : ¬ (X b).Countable := fun hc ↦ hb (hc.mono inter_subset_right)
  have rows (h : U) : ∃ c : C, ∃ q : ℚ,
      (q : ℝ) ∈ translationDomain b.1 c.1 h ∧
      EqOn (fun x ↦ c.1.map (x + h)) (fun x ↦ b.1.map x + f h)
        (translationDomain b.1 c.1 h) := by
    obtain ⟨c, hc, q, hq, he⟩ := countable_of_analytic_translation hC
      (fun x hx ↦ hcov ⟨x, hx⟩) hX (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2)
      (h := h) (fun x hx ↦ ⟨U.add_mem hx.1 h.2, hadd x hx.1 h h.2⟩)
    exact ⟨⟨c, hc⟩, q, hq, he⟩
  choose c q hq he using rows
  have hunc : ¬ (univ : Set U).Countable := by
    intro hc
    apply hU ((hc.image Subtype.val).mono ?_)
    exact fun x hx ↦ ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  let H (k : C × ℚ) := {h : U | (c h, q h) = k}
  have hUH : (univ : Set U) ⊆ ⋃ k, H k := fun h _ ↦ mem_iUnion.mpr ⟨(c h, q h), rfl⟩
  obtain ⟨k, hk⟩ := exists_not_countable_inter_of_subset_iUnion hunc hUH
  have hH : ¬ (H k).Countable := fun hc ↦ hk (hc.mono inter_subset_right)
  let slope := deriv b.1.map (k.2 : ℝ)
  have hcd : EqOn (deriv k.1.1.map) (fun _ ↦ slope) k.1.1.domain := by
    apply analytic_eqOn_of_uncountable k.1.1.analytic.deriv analyticOnNhd_const
      (convex_Ioo _ _).isPreconnected
    intro hc
    apply hH
    apply (hc.preimage (f := fun h : U ↦ (k.2 : ℝ) + h)
      (fun _ _ he ↦ Subtype.ext (add_left_cancel he))).mono
    intro h hh
    have hcq : c h = k.1 ∧ q h = k.2 := Prod.mk.inj (show (c h, q h) = k from hh)
    have hq' := hq h
    have hd := deriv_analytic_translation (he h) hq'
    change (k.2 : ℝ) + (h : ℝ) ∈ k.1.1.domain ∧
      deriv k.1.1.map ((k.2 : ℝ) + h) = slope
    have hm : (q h : ℝ) + (h : ℝ) ∈ (c h).1.domain := hq'.2
    exact by simpa only [hcq.1, hcq.2, slope] using And.intro hm hd
  have hHn : (H k).Nonempty := by
    by_contra hn
    exact hH ((not_nonempty_iff_eq_empty.mp hn) ▸ countable_empty)
  obtain ⟨h₀, hh₀⟩ := hHn
  have hc₀ : c h₀ = k.1 := (Prod.mk.inj (show (c h₀, q h₀) = k from hh₀)).1
  have hbd : EqOn (deriv b.1.map) (fun _ ↦ slope) b.1.domain := by
    apply b.1.analytic.deriv.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_Ioo _ _).isPreconnected (hq h₀).1
    filter_upwards [(translationDomain_open b.1 (c h₀).1 h₀).mem_nhds (hq h₀)] with z hz
    have hzm : z + (h₀ : ℝ) ∈ k.1.1.domain := by
      simpa only [hc₀] using (show z + (h₀ : ℝ) ∈ (c h₀).1.domain from hz.2)
    have hdc : deriv (c h₀).1.map (z + h₀) = slope := by
      simpa only [hc₀] using hcd hzm
    exact (deriv_analytic_translation (he h₀) hz).symm.trans hdc
  obtain ⟨d, hd⟩ := analytic_affine_of_deriv hbd
  let midpoint (i : C) : ℝ := ((i.1.left : ℝ) + i.1.right) / 2
  let error (i : C) : ℝ := i.1.map (midpoint i) - slope * midpoint i - d
  refine ⟨slope, (countable_range error).mono ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  let u : U := ⟨h, hh⟩
  have hf := analytic_affine_of_translation hd (he u) (hq u)
  have hm : midpoint (c u) ∈ (c u).1.domain := by
    have hmem := (hq u).2
    change (c u).1.left < midpoint (c u) ∧ midpoint (c u) < (c u).1.right
    dsimp only [midpoint]
    constructor <;> linarith [hmem.1, hmem.2]
  refine ⟨c u, ?_⟩
  have hv := hf hm
  change error (c u) = f h - slope * h
  dsimp only [error]
  change (c u).1.map (midpoint (c u)) = slope * midpoint (c u) + (d + f h - slope * h) at hv
  linarith only [hv]

theorem unique_analytic_additive_slope {U : Set ℝ} (hU : ¬ U.Countable) {f : ℝ → ℝ}
    {a b : ℝ} (ha : ((fun x ↦ f x - a * x) '' U).Countable)
    (hb : ((fun x ↦ f x - b * x) '' U).Countable) : a = b := by
  by_contra hn
  have hd : (image2 (· - ·) ((fun x ↦ f x - a * x) '' U)
      ((fun x ↦ f x - b * x) '' U)).Countable := ha.image2 hb _
  have hc : ((fun x ↦ (b - a) * x) '' U).Countable := by
    apply hd.mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x - a * x, ⟨x, hx, rfl⟩, f x - b * x, ⟨x, hx, rfl⟩, by ring⟩
  exact hU (countable_of_injective_of_countable_image
    (mul_right_injective₀ (sub_ne_zero.mpr (Ne.symm hn))).injOn hc)

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
