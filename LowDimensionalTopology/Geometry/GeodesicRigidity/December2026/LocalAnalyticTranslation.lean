module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalAnalyticCover
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

def translationDomain (b c : AnalyticPiece) (h : ℝ) : Set ℝ :=
  b.domain ∩ (fun x ↦ x + h) ⁻¹' c.domain

theorem translationDomain_open (b c : AnalyticPiece) (h : ℝ) :
    IsOpen (translationDomain b c h) :=
  isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_id.add_const h))

theorem translationDomain_convex (b c : AnalyticPiece) (h : ℝ) :
    Convex ℝ (translationDomain b c h) :=
  (convex_Ioo _ _).inter ((convex_Ioo _ _).translate_preimage_left h)

theorem open_nonempty_rational {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q : ℚ, (q : ℝ) ∈ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
  obtain ⟨q, hq⟩ := exists_rat_btwn (hlu.1.trans hlu.2)
  exact ⟨q, hsub hq⟩

theorem countable_of_analytic_translation {U X : Set ℝ} {f : ℝ → ℝ}
    {b : AnalyticPiece} {C : Set AnalyticPiece} (hC : C.Countable)
    (hcov : ∀ x ∈ U, ∃ c ∈ C, x ∈ c.domain ∧ c.map x = f x)
    (hX : ¬ X.Countable) (hXb : X ⊆ b.domain)
    (hXf : ∀ x ∈ X, b.map x = f x) {h : ℝ}
    (hadd : ∀ x ∈ X, x + h ∈ U ∧ f (x + h) = f x + f h) :
    ∃ c ∈ C, ∃ q : ℚ, (q : ℝ) ∈ translationDomain b c h ∧
      EqOn (fun x ↦ c.map (x + h)) (fun x ↦ b.map x + f h)
        (translationDomain b c h) := by
  classical
  let : Countable C := hC.to_subtype
  let Y (c : C) := {x ∈ X | x + h ∈ c.1.domain ∧ c.1.map (x + h) = f (x + h)}
  have hcover : X ⊆ ⋃ c : C, Y c := by
    intro x hx
    obtain ⟨c, hc, hmem, he⟩ := hcov (x + h) (hadd x hx).1
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, hx, hmem, he⟩
  obtain ⟨c, hc⟩ := exists_not_countable_inter_of_subset_iUnion hX hcover
  have hY : ¬ (Y c).Countable := fun hy ↦ hc (hy.mono inter_subset_right)
  have hYD : Y c ⊆ translationDomain b c.1 h := fun _ hx ↦ ⟨hXb hx.1, hx.2.1⟩
  have heq : EqOn (fun x ↦ c.1.map (x + h)) (fun x ↦ b.map x + f h)
      (translationDomain b c.1 h) := by
    apply analytic_eqOn_of_uncountable (I := translationDomain b c.1 h)
      (fun x hx ↦ (c.1.analytic _ hx.2).comp (f := fun z : ℝ ↦ z + h)
        (analyticAt_id.add analyticAt_const))
      (fun x hx ↦ (b.analytic x hx.1).add analyticAt_const)
      (translationDomain_convex b c.1 h).isPreconnected
    intro hcount
    apply hY (hcount.mono ?_)
    intro x hx
    exact ⟨hYD hx, hx.2.2.trans ((hadd x hx.1).2.trans (by
      change f x + f h = b.map x + f h
      rw [hXf x hx.1]))⟩
  have hn : (Y c).Nonempty := by
    by_contra hn
    exact hY ((not_nonempty_iff_eq_empty.mp hn) ▸ countable_empty)
  obtain ⟨q, hq⟩ := open_nonempty_rational (translationDomain_open b c.1 h) (hn.mono hYD)
  exact ⟨c.1, c.2, q, hq, heq⟩

theorem deriv_analytic_translation {b c : AnalyticPiece} {h d x : ℝ}
    (heq : EqOn (fun z ↦ c.map (z + h)) (fun z ↦ b.map z + d)
      (translationDomain b c h)) (hx : x ∈ translationDomain b c h) :
    deriv c.map (x + h) = deriv b.map x := by
  have he : (fun z ↦ c.map (z + h)) =ᶠ[𝓝 x] (fun z ↦ b.map z + d) := by
    filter_upwards [(translationDomain_open b c h).mem_nhds hx] with z hz
    exact heq hz
  simpa only [deriv_comp_add_const, deriv_add_const] using he.deriv_eq

theorem analytic_affine_of_deriv {b : AnalyticPiece} {slope : ℝ}
    (hd : ∀ x ∈ b.domain, deriv b.map x = slope) :
    ∃ d : ℝ, EqOn b.map (fun x ↦ slope * x + d) b.domain := by
  apply isOpen_Ioo.exists_eq_add_of_deriv_eq (convex_Ioo _ _).isPreconnected
    b.analytic.differentiableOn
    (fun x _ ↦ ((hasDerivAt_id x).const_mul slope).differentiableAt.differentiableWithinAt)
  intro x hx
  change deriv b.map x = deriv (fun y : ℝ ↦ slope * y) x
  rw [deriv_const_mul_id]
  exact hd x hx

theorem analytic_affine_of_translation {b c : AnalyticPiece} {h e slope d x : ℝ}
    (hb : EqOn b.map (fun z ↦ slope * z + d) b.domain)
    (heq : EqOn (fun z ↦ c.map (z + h)) (fun z ↦ b.map z + e)
      (translationDomain b c h)) (hx : x ∈ translationDomain b c h) :
    EqOn c.map (fun z ↦ slope * z + (d + e - slope * h)) c.domain := by
  apply c.analytic.eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const)
    (convex_Ioo _ _).isPreconnected hx.2
  have hn : (fun z : ℝ ↦ z - h) ⁻¹' translationDomain b c h ∈ 𝓝 (x + h) := by
    apply ((translationDomain_open b c h).preimage (continuous_id.sub continuous_const)).mem_nhds
    change (x + h) - h ∈ translationDomain b c h
    simpa only [add_sub_cancel_right] using hx
  filter_upwards [hn] with z hz
  have he := heq hz
  have hbz := hb hz.1
  dsimp only at he hbz
  rw [sub_add_cancel] at he
  rw [he, hbz]
  change slope * (z - h) + d + e = slope * z + (d + e - slope * h)
  ring

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
