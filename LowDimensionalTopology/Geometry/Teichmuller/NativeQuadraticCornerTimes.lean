module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Actual times near a non-pausing corner

The unchanged parameter has values different from its corner value
arbitrarily close on both sides. A compact side tail then transfers
approach to the vertex into approach to its endpoint parameter.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- No interval pause implies non-vertex values arbitrarily near an
interior time from the left, in the actual original parameter. -/
theorem NativePathHasNoPause.frequently_left_ne
    {X : Type} [TopologicalSpace X] {a b : X} {γ : Path a b}
    (hγ : NativePathHasNoPause γ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃ᶠ s in 𝓝[<] u, γ.extend s ≠ γ.extend u := by
  by_contra h
  have he : ∀ᶠ s in 𝓝[<] u, γ.extend s = γ.extend u := by
    simpa only [not_not] using Filter.not_frequently.mp h
  obtain ⟨d, hdu, hd⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨s, hs, hsu⟩ := exists_between (max_lt hu0 hdu)
  obtain ⟨t, hst, htu⟩ := exists_between hsu
  have hs0 : 0 < s := (le_max_left 0 d).trans_lt hs
  have hds : d < s := (le_max_right 0 d).trans_lt hs
  let sI : unitInterval := ⟨s, ⟨hs0.le, hsu.le.trans hu1⟩⟩
  let tI : unitInterval := ⟨t, ⟨(hs0.trans hst).le, htu.le.trans hu1⟩⟩
  obtain ⟨v, hv, hne⟩ := hγ sI tI hst
  have hvd : d < (v : ℝ) := hds.trans_le hv.1
  have hvu : (v : ℝ) < u := (show (v : ℝ) ≤ t from hv.2).trans_lt htu
  have hvs : γ v = γ sI := by
    have h₁ := hd ⟨hvd, hvu⟩
    have h₂ := hd ⟨hds, hsu⟩
    have he : γ.extend (v : ℝ) = γ.extend s := h₁.trans h₂.symm
    rw [γ.extend_apply v.property,
      γ.extend_apply (show s ∈ Icc (0 : ℝ) 1 from sI.property)] at he
    exact he
  exact hne hvs

/-- No interval pause implies non-vertex values arbitrarily near an
interior time from the right, in the actual original parameter. -/
theorem NativePathHasNoPause.frequently_right_ne
    {X : Type} [TopologicalSpace X] {a b : X} {γ : Path a b}
    (hγ : NativePathHasNoPause γ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∃ᶠ s in 𝓝[>] u, γ.extend s ≠ γ.extend u := by
  by_contra h
  have he : ∀ᶠ s in 𝓝[>] u, γ.extend s = γ.extend u := by
    simpa only [not_not] using Filter.not_frequently.mp h
  obtain ⟨d, hud, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨t, hut, ht⟩ := exists_between (lt_min hu1 hud)
  obtain ⟨s, hus, hst⟩ := exists_between hut
  have ht1 : t < 1 := ht.trans_le (min_le_left 1 d)
  have htd : t < d := ht.trans_le (min_le_right 1 d)
  let sI : unitInterval := ⟨s, ⟨hu0.trans hus.le, (hst.trans ht1).le⟩⟩
  let tI : unitInterval := ⟨t, ⟨hu0.trans hut.le, ht1.le⟩⟩
  obtain ⟨v, hv, hne⟩ := hγ sI tI hst
  have huv : u < (v : ℝ) := hus.trans_le hv.1
  have hvd : (v : ℝ) < d := (show (v : ℝ) ≤ t from hv.2).trans_lt htd
  have hvs : γ v = γ sI := by
    have h₁ := hd ⟨huv, hvd⟩
    have h₂ := hd ⟨hus, hst.trans htd⟩
    have he : γ.extend (v : ℝ) = γ.extend s := h₁.trans h₂.symm
    rw [γ.extend_apply v.property,
      γ.extend_apply (show s ∈ Icc (0 : ℝ) 1 from sI.property)] at he
    exact he
  exact hne hvs

/-- Approach to the unique terminal value of a compact side forces every
nonterminal value into any prescribed terminal parameter tail. -/
theorem eventually_mem_terminal_side_tail
    {α : Type} {l : Filter α} {f : α → ℂ} {g : ℝ → ℂ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 (g b))) (hg : ContinuousOn g (Icc a b))
    (hunique : ∀ t ∈ Ico a b, g t ≠ g b)
    (hmem : ∀ᶠ x in l, f x ∈ g '' Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, f x ≠ g b → ∃ t ∈ Ioo (b - ε) b, f x = g t := by
  have hsub : Icc a (b - ε) ⊆ Icc a b :=
    Icc_subset_Icc le_rfl (sub_le_self _ hε.le)
  have hclosed : IsClosed (g '' Icc a (b - ε)) :=
    (isCompact_Icc.image_of_continuousOn (hg.mono hsub)).isClosed
  have hb : g b ∈ (g '' Icc a (b - ε))ᶜ := by
    rintro ⟨t, ht, he⟩
    exact hunique t ⟨ht.1, ht.2.trans_lt (sub_lt_self _ hε)⟩ he
  filter_upwards [hmem, hf.eventually (hclosed.isOpen_compl.mem_nhds hb)] with x hx hout hne
  obtain ⟨t, ht, he⟩ := hx
  refine ⟨t, ⟨?_, ?_⟩, he.symm⟩
  · by_contra h
    exact hout ⟨t, ⟨ht.1, le_of_not_gt h⟩, he⟩
  · exact lt_of_le_of_ne ht.2 (fun h => hne (he.symm.trans (congrArg g h)))

/-- The analogous initial-tail statement retains the original side
parameter and follows from compactness away from its initial endpoint. -/
theorem eventually_mem_initial_side_tail
    {α : Type} {l : Filter α} {f : α → ℂ} {g : ℝ → ℂ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 (g a))) (hg : ContinuousOn g (Icc a b))
    (hunique : ∀ t ∈ Ioc a b, g t ≠ g a)
    (hmem : ∀ᶠ x in l, f x ∈ g '' Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, f x ≠ g a → ∃ t ∈ Ioo a (a + ε), f x = g t := by
  have hsub : Icc (a + ε) b ⊆ Icc a b :=
    Icc_subset_Icc (le_add_of_nonneg_right hε.le) le_rfl
  have hclosed : IsClosed (g '' Icc (a + ε) b) :=
    (isCompact_Icc.image_of_continuousOn (hg.mono hsub)).isClosed
  have ha : g a ∈ (g '' Icc (a + ε) b)ᶜ := by
    rintro ⟨t, ht, he⟩
    exact hunique t ⟨(lt_add_of_pos_right a hε).trans_le ht.1, ht.2⟩ he
  filter_upwards [hmem, hf.eventually (hclosed.isOpen_compl.mem_nhds ha)] with x hx hout hne
  obtain ⟨t, ht, he⟩ := hx
  refine ⟨t, ⟨?_, ?_⟩, he.symm⟩
  · exact lt_of_le_of_ne ht.1 (fun h => hne (he.symm.trans (congrArg g h.symm)))
  · by_contra h
    exact hout ⟨t, ⟨le_of_not_gt h, ht.2⟩, he⟩

end LowDimensionalTopology.Geometry.Teichmuller
