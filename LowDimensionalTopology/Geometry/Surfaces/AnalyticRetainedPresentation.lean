/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCorePresentation
public import LowDimensionalTopology.Geometry.Surfaces.CuspFilledCompactRegion
public import LowDimensionalTopology.Geometry.Surfaces.Topology.RegularClosedAnnularSide

/-! A compact regular closed analytic region with a finite family of analytic circle coordinates yields the original retained presentation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


/-- Fix the side of each circle separately and shrink into simultaneous
disjoint neighborhoods. The resulting disk deletions retain the given
boundary and preserve the analytic structure on the given open carrier. -/
theorem hasFinitePresentation_of_compact_round_region
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    {Y : Type} [TopologicalSpace Y] (T : RiemannSurface Y)
    (K : Set Y) (i : S → Y) (hi : IsEmbedding i)
    (ha : RiemannAnalyticMap A T.toRiemannAtlas (i ∘ (Subtype.val : U → S)))
    (hk : IsCompact K) (hc : IsConnected K) (hreg : K ⊆ closure (interior K))
    (hsub : range i ⊆ K) (hf : (K \ range i).Finite) (hfront : i '' (U : Set S)ᶜ = frontier K)
    {n : ℕ} (e : Fin n → OpenPartialHomeomorph ℂ Y)
    (hd : Pairwise (fun a b => Disjoint (e a '' Metric.sphere (0 : ℂ) 1)
      (e b '' Metric.sphere (0 : ℂ) 1)))
    (hb : frontier K = ⋃ a, e a '' Metric.sphere (0 : ℂ) 1)
    (he : ∀ a, Metric.sphere (0 : ℂ) 1 ⊆ (e a).source)
    (han : ∀ a, ∀ d ∈ T.charts, AnalyticOnNhd ℂ ((e a).trans d) ((e a).trans d).source) :
    HasFiniteRetainedConformalPresentation U A := by
  let := T.t2Space
  let C := fun a => e a '' Metric.sphere (0 : ℂ) 1
  have hcC (a : Fin n) : IsCompact (C a) :=
    (isCompact_sphere _ _).image_of_continuousOn ((e a).continuousOn.mono (he a))
  obtain ⟨W, ho, hw, hdis⟩ := exists_pairwise_disjoint_open_of_compact C hcC hd
  have hface (a : Fin n) : frontier K ∩ W a = C a := by
    rw [hb]
    apply subset_antisymm
    · rintro y ⟨hy, hyw⟩
      obtain ⟨b, hyb⟩ := mem_iUnion.mp hy
      have heq : b = a := by
        by_contra hn
        exact disjoint_left.mp (hdis hn) (hw b hyb) hyw
      exact heq ▸ (show y ∈ C b from hyb)
    · exact fun y hy => ⟨mem_iUnion.mpr ⟨a, hy⟩, hw a hy⟩
  choose g r hr ht hband hside hcircle hg using fun a =>
    exists_outer_regularClosed_annular_chart K (W a) hk.isClosed hreg (ho a) (e a) (he a) (hface a)
  let D : RoundCoreCollars K :=
    { compact := hk
      count := n
      e := g
      disjoint := fun a b hab => (hdis hab).mono (ht a) (ht b)
      r := r
      one_lt := hr
      band := hband
      side := hside
      boundary := hb.trans (iUnion_congr hcircle).symm }
  have hne : (interior K).Nonempty := by
    obtain ⟨x, hx⟩ := hc.nonempty
    obtain ⟨y, _, hy⟩ := mem_closure_iff.mp (hreg hx) univ isOpen_univ (mem_univ x)
    exact ⟨y, hy⟩
  exact D.presentation_of_embedding T hc hne (fun a c hac => hg a c (han a c hac))
    i hi ha hsub hf hfront


end LowDimensionalTopology.Geometry.Surfaces
