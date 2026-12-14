/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SumChartExtension
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Extending product coordinates over the zero level of a half-open interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

variable {X : Type*} [TopologicalSpace X] {D W : Set X}

/-- Matching approach filters are sufficient to extend an interior product
homeomorphism across the zero section, keeping the new points fixed. -/
theorem exists_halfOpenCollarExtension
    (e : D ≃ₜ W × Ioo (0 : ℝ) 1) (hd : ∀ x ∈ D, x ∉ closure W)
    (he : ∀ w : W, ∀ l : Filter D,
      Tendsto (fun x => x.val) l (𝓝 w.val) ↔
        Tendsto (fun x => (e x).1.val) l (𝓝 w.val) ∧
        Tendsto (fun x => (e x).2.val) l (𝓝 (0 : ℝ))) :
    ∃ H : (D ∪ W : Set X) ≃ₜ W × Ico (0 : ℝ) 1,
      (∀ x : D, H ⟨x.val, Or.inl x.property⟩ =
        ((e x).1, ⟨(e x).2.val, (e x).2.property.1.le, (e x).2.property.2⟩)) ∧
      (∀ w : W, H ⟨w.val, Or.inr w.property⟩ = (w, ⟨0, le_rfl, zero_lt_one⟩)) := by
  let f := (Subtype.val : D → X)
  let u := (Subtype.val : W → X)
  let g : D → X × ℝ := fun x => ((e x).1.val, (e x).2.val)
  let v : W → X × ℝ := fun w => (w.val, 0)
  have hg : IsEmbedding g := (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp e.isEmbedding
  have hv : IsEmbedding v := IsEmbedding.of_comp
    (continuous_subtype_val.prodMk continuous_const) continuous_fst IsEmbedding.subtypeVal
  have hfu (x : D) : f x ∉ closure (range u) := by
    rw [show range u = W from Subtype.range_val]
    exact hd x x.property
  have hgv (x : D) : g x ∉ closure (range v) := by
    have hz : closure (range v) ⊆ {y : X × ℝ | y.2 = 0} :=
      closure_minimal (by rintro _ ⟨w, rfl⟩; rfl) (isClosed_eq continuous_snd continuous_const)
    exact fun h => (e x).2.property.1.ne' (hz h)
  have hl (w : W) (l : Filter D) :
      Tendsto f l (𝓝 (u w)) ↔ Tendsto g l (𝓝 (v w)) := by
    rw [he w l]
    exact ⟨fun h => h.1.prodMk_nhds h.2, fun h => ⟨h.fst_nhds, h.snd_nhds⟩⟩
  obtain ⟨H, h₁, h₂⟩ := homeomorph_unions_of_matching_limits
    IsEmbedding.subtypeVal hg IsEmbedding.subtypeVal hv hfu hgv hl
  have hs : D ∪ W = range f ∪ range u := by simp [f, u]
  have ht : range g ∪ range v = W ×ˢ Ico (0 : ℝ) 1 := by
    apply subset_antisymm
    · rintro _ (⟨x, rfl⟩ | ⟨w, rfl⟩)
      · exact ⟨(e x).1.property, (e x).2.property.1.le, (e x).2.property.2⟩
      · exact ⟨w.property, le_rfl, zero_lt_one⟩
    · rintro ⟨w, r⟩ ⟨hw, hr, hr'⟩
      change (0 : ℝ) ≤ r at hr
      rcases hr.eq_or_lt with rfl | hpos
      · exact Or.inr ⟨⟨w, hw⟩, rfl⟩
      · obtain ⟨x, hx⟩ := e.surjective (⟨w, hw⟩, ⟨r, hpos, hr'⟩)
        exact Or.inl ⟨x, by simp [g, hx]⟩
  refine ⟨(Homeomorph.setCongr hs).trans
    (H.trans ((Homeomorph.setCongr ht).trans (Homeomorph.Set.prod _ _))), ?_, ?_⟩
  · intro x
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (h₁ x))) (Subtype.ext (congrArg Prod.snd (h₁ x)))
  · intro w
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (h₂ w))) (Subtype.ext (congrArg Prod.snd (h₂ w)))

end LowDimensionalTopology.Geometry.Teichmuller
