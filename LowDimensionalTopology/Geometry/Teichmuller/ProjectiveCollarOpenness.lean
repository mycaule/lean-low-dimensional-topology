/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ProjectiveCollarComparison

/-! A positive ray at infinity has a neighborhood avoiding all bounded minimum lengths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
variable {X : Type} [TopologicalSpace X]
local notation "A₀" => EssentialSimpleFreeClass X
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "W₀" => Ioi (0 : ℝ)
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
variable {κ J : Type*} (F : Finset κ) (hF : F.Nonempty) (a : κ → EssentialSimpleFreeClass X)

variable {Y : Type*} [TopologicalSpace Y] (f : Y → NonzeroNonnegativeSpectrum X)
variable (K : Finset (EssentialSimpleFreeClass X))
local notation "P₀" => ProjectiveNonnegativeSpectrum X

include K in
/-- The thick part together with exactly the added rays in the same positive
coordinate domain is relatively open in the full projective compactification. -/
theorem isOpen_projective_thick_collar
    (hc : ∀ b : ℝ, IsCompact {y : Y | testMass K id (f y).val ≤ b})
    (hf : IsEmbedding (π₀ ∘ f))
    (hp : ∀ y, f y ∈ positiveFiniteSpectrumDomain F a)
    (hm : Continuous (fun y => testMin F hF a (f y).val)) :
    IsOpen ((Subtype.val : closure (range (π₀ ∘ f)) → P₀) ⁻¹'
      ((π₀ ∘ f) '' {y | 1 < testMin F hF a (f y).val} ∪
        ((closure (range (π₀ ∘ f)) \ range (π₀ ∘ f)) ∩ finiteSpectrumProjectiveDomain F a))) := by
  let p := π₀ ∘ f
  let R := range p
  let S := {y | 1 < testMin F hF a (f y).val}
  let U := finiteSpectrumProjectiveDomain F a
  have hs : IsOpen S := isOpen_lt continuous_const hm
  have hpre : Sᶜ = p ⁻¹' closure (p '' Sᶜ) :=
    hs.isClosed_compl.closure_eq.symm.trans (hf.closure_eq_preimage_closure_image _)
  have hnew {x} (hx : x ∈ U) (hn : x ∉ R) : x ∉ closure (p '' Sᶜ) := by
    let l := comap p (𝓝 x)
    have ht := tendsto_inv_testMin_of_proper_mass F hF a f K hc hf.continuous
      ⟨x, hx⟩ hn id hp l tendsto_comap
    have he : S ∈ l := by
      filter_upwards [ht.eventually_lt_const zero_lt_one] with y hy
      exact (inv_lt_one₀ ((mem_positiveFiniteSpectrumDomain_iff F hF a _).mp (hp y))).mp hy
    obtain ⟨V, hV, hvs⟩ := mem_comap.mp he
    intro h
    obtain ⟨_, hy, y, hys, rfl⟩ := mem_closure_iff_nhds.mp h _ hV
    exact hys (hvs hy)
  have he : (Subtype.val : closure R → P₀) ⁻¹' (p '' S ∪ ((closure R \ R) ∩ U)) =
      (Subtype.val : closure R → P₀) ⁻¹' (U \ closure (p '' Sᶜ)) := by
    ext x
    simp only [mem_preimage]
    constructor
    · rintro (⟨y, hy, hyx⟩ | ⟨⟨_, hn⟩, hx⟩)
      · rw [← hyx]
        exact ⟨mem_image_of_mem _ (hp y), fun h => (show y ∈ Sᶜ by rw [hpre]; exact h) hy⟩
      · exact ⟨hx, hnew hx hn⟩
    · rintro ⟨hx, hn⟩
      by_cases hr : x.val ∈ R
      · obtain ⟨y, hy⟩ := hr
        exact Or.inl ⟨y, of_not_not fun h => hn (subset_closure ⟨y, h, hy⟩), hy⟩
      · exact Or.inr ⟨⟨x.property, hr⟩, hx⟩
  rw [he]
  exact ((isOpen_finiteSpectrumProjectiveDomain F hF a).sdiff isClosed_closure).preimage
    continuous_subtype_val

end LowDimensionalTopology.Geometry.Teichmuller
