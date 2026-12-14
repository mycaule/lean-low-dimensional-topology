/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.LegendreGraphChart
public import LowDimensionalTopology.Geometry.Surfaces.OriginalLegendreConnected

/-! The two types of nonsingular coordinate projection on the affine Legendre cubic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped OnePoint Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces.Legendre


variable {l : LegendreParameter}

abbrev Z (a : LegendreAffineCurve l) : ℂ := projection l a
abbrev W (a : LegendreAffineCurve l) : ℂ := a.val.2

def slope (l : LegendreParameter) (z : ℂ) := (z - 1) * (z - l.val) +
  z * (z - l.val) + z * (z - 1)

theorem analyticAt_cubic (z : ℂ) : AnalyticAt ℂ (cubic l) z := by
  unfold cubic
  fun_prop

theorem hasDerivAt_cubic (z : ℂ) : HasDerivAt (cubic l) (slope l z) z := by
  have h := ((hasDerivAt_id' z).mul ((hasDerivAt_id' z).sub_const 1)).mul
    ((hasDerivAt_id' z).sub_const l.val)
  convert h using 1
  · rfl
  · simp only [slope, Pi.mul_apply]; ring

theorem slope_ne_zero (a : LegendreAffineCurve l) (h : W a = 0) : slope l (Z a) ≠ 0 := by
  have he : Z a * (Z a - 1) * (Z a - l.val) = W a ^ 2 := a.property.symm
  rw [h, zero_pow (by decide : 2 ≠ 0)] at he
  rcases mul_eq_zero.mp he with he | he
  · rcases mul_eq_zero.mp he with h0 | h1
    · simp [slope, h0, l.property.1]
    · rw [sub_eq_zero.mp h1]
      simpa [slope] using sub_ne_zero.mpr l.property.2.symm
  · rw [sub_eq_zero.mp he]
    simpa [slope] using mul_ne_zero l.property.1 (sub_ne_zero.mpr l.property.2)

theorem continuous_z : Continuous (Z (l := l)) := continuous_projection l
theorem continuous_w : Continuous (W (l := l)) := continuous_subtype_val.snd

theorem continuous_at_of_coordinates (b : ℂ → LegendreAffineCurve l) (z : ℂ)
    (hx : ContinuousAt (Z ∘ b) z) (hy : ContinuousAt (W ∘ b) z) : ContinuousAt b z :=
  by
    apply (Topology.IsInducing.subtypeVal (t := {zw : ℂ × ℂ | zw.2 ^ 2 =
      zw.1 * (zw.1 - 1) * (zw.1 - l.val)})).continuousAt_iff.mpr
    exact hx.prodMk_nhds hy

theorem exists_coordinates (z w : ℂ) (h : w ^ 2 = cubic l z) :
    ∃ a : LegendreAffineCurve l, Z a = z ∧ W a = w :=
  ⟨⟨(z,w), h⟩, rfl, rfl⟩

abbrev AffChart (l : LegendreParameter) := OpenPartialHomeomorph (LegendreAffineCurve l) ℂ

def Good (e : AffChart l) : Prop :=
  (⇑e = Z ∨ ⇑e = W) ∧
    ∀ z ∈ e.target, AnalyticAt ℂ (Z ∘ e.symm) z ∧ AnalyticAt ℂ (W ∘ e.symm) z

theorem shrink {e : AffChart l} {a : LegendreAffineCurve l} (ha : a ∈ e.source)
    (hz : AnalyticAt ℂ (Z ∘ e.symm) (e a)) (hw : AnalyticAt ℂ (W ∘ e.symm) (e a))
    (he : ⇑e = Z ∨ ⇑e = W) : ∃ d : AffChart l, a ∈ d.source ∧ Good d ∧ ⇑d = ⇑e := by
  let s := {y | AnalyticAt ℂ (Z ∘ e.symm) (e y) ∧ AnalyticAt ℂ (W ∘ e.symm) (e y)}
  have hs : s ∈ 𝓝 a := (e.continuousAt ha).eventually
    (hz.eventually_analyticAt.and hw.eventually_analyticAt)
  refine ⟨e.restr s, ⟨ha, mem_interior_iff_mem_nhds.mpr hs⟩, ⟨he, ?_⟩, rfl⟩
  intro z ht
  have hd : e.symm z ∈ s := interior_subset ((e.restr s).map_target ht).2
  have heq : e (e.symm z) = z := (e.restr s).right_inv ht
  rw [← heq]
  exact hd


theorem analytic_coord (e : AffChart l) {a : LegendreAffineCurve l} (ha : a ∈ e.source) :
    AnalyticAt ℂ (e ∘ e.symm) (e a) :=
  analyticAt_id.congr (e.open_target.eventually_mem (e.map_source ha) |>.mono
    fun _ h => (e.right_inv h).symm)

theorem z_chart (a : LegendreAffineCurve l) (hw : W a ≠ 0) :
    ∃ e : AffChart l, a ∈ e.source ∧ Good e ∧ ⇑e = Z := by
  have hs : deriv (fun z : ℂ => z ^ 2) (W a) ≠ 0 := by
    simpa using mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hw
  obtain ⟨e, ha, he, hy⟩ := graph_chart Z W (cubic l) (fun z => z ^ 2)
    continuous_z continuous_w (fun a => a.property.symm)
    (fun _ _ hz hw => Subtype.ext (Prod.ext hz hw)) (fun z w h => exists_coordinates z w h.symm)
    continuous_at_of_coordinates analyticAt_cubic (fun _ => by fun_prop) a hs
  have hx := analytic_coord e ha
  rw [he] at hx hy
  obtain ⟨d, hd, hg, hd'⟩ := shrink ha (by rw [he]; exact hx) (by rw [he]; exact hy) (Or.inl he)
  exact ⟨d, hd, hg, hd'.trans he⟩

theorem w_chart (a : LegendreAffineCurve l) (hw : W a = 0) :
    ∃ e : AffChart l, a ∈ e.source ∧ Good e ∧ ⇑e = W := by
  have hs : deriv (cubic l) (Z a) ≠ 0 := by
    rw [(hasDerivAt_cubic _).deriv]
    exact slope_ne_zero a hw
  obtain ⟨e, ha, he, hy⟩ := graph_chart W Z (fun z => z ^ 2) (cubic l)
    continuous_w continuous_z (fun a => a.property)
    (fun _ _ hw hz => Subtype.ext (Prod.ext hz hw))
    (fun w z h => by
      obtain ⟨b, hb, hb'⟩ := exists_coordinates z w h
      exact ⟨b, hb', hb⟩)
    (fun b z hw hz => continuous_at_of_coordinates b z hz hw) (fun _ => by fun_prop)
    analyticAt_cubic a hs
  have hx := analytic_coord e ha
  rw [he] at hx hy
  obtain ⟨d, hd, hg, hd'⟩ := shrink ha (by rw [he]; exact hy) (by rw [he]; exact hx) (Or.inr he)
  exact ⟨d, hd, hg, hd'.trans he⟩

end LowDimensionalTopology.Geometry.Surfaces.Legendre
