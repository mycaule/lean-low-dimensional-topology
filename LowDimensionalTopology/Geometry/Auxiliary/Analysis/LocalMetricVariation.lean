module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Actual curve variation from local metrics

Finite subdivision shows that locally equal extended pair distances give the
same total variation. An original path-length distance hypothesis then makes
an actual local isometry globally nonexpanding.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

theorem eVariationOn_eq_of_pair_edist_eq
    {α M N : Type*} [LinearOrder α] [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    (f : α → M) (g : α → N) (s : Set α)
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) = edist (g x) (g y)) :
    eVariationOn f s = eVariationOn g s := by
  unfold eVariationOn
  congr 1 with p : 1
  apply Finset.sum_congr rfl
  intro i _
  exact h _ (p.2.property.2 (i + 1)) _ (p.2.property.2 i)

/-- Variation of a continuous curve depends only on its actual local metric.
The proof uses a finite subdivision through the real neighbourhoods on which
the pairwise extended distances agree. -/
theorem eVariationOn_unit_eq_of_locally_pair_edist_eq
    {M N : Type*} [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    (f : I → M) (g : I → N)
    (hlocal : ∀ t : I, ∃ W ∈ 𝓝 t, ∀ u ∈ W, ∀ v ∈ W,
      edist (f u) (f v) = edist (g u) (g v)) :
    eVariationOn f univ = eVariationOn g univ := by
  choose W hW hbound using hlocal
  choose V hVW hVo htV using fun t => mem_nhds_iff.mp (hW t)
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hVo (by
      intro x _
      exact mem_iUnion.mpr ⟨x, htV x⟩)
  have hpiece (i : ℕ) : eVariationOn f (Icc (t i) (t (i + 1))) =
      eVariationOn g (Icc (t i) (t (i + 1))) := by
    obtain ⟨j, hj⟩ := hcover i
    exact eVariationOn_eq_of_pair_edist_eq f g _ (fun u hu v hv => hbound j u (hVW j (hj hu))
      v (hVW j (hj hv)))
  have hI : Icc (t 0) (t n) = (univ : Set I) := by
    rw [ht0, hn n le_rfl]
    exact eq_univ_iff_forall.mpr (fun _ => ⟨bot_le, le_top⟩)
  have hf := eVariationOn.sum' f hmono (n := n)
  have hg := eVariationOn.sum' g hmono (n := n)
  rw [hI] at hf hg
  rw [← hf, ← hg]
  exact Finset.sum_congr rfl (fun i _ => hpiece i)

/-- A relative local isometry preserves the genuine variation of each continuous path. -/
theorem relative_local_isometry_curve_variation
    {C M N : Type*} [TopologicalSpace C] [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    (p : C → M) (d : C → N)
    (hmetric : ∀ z : C, ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      edist (p u) (p v) = edist (d u) (d v))
    (Γ : I → C) (hΓ : Continuous Γ) :
    eVariationOn (p ∘ Γ) univ = eVariationOn (d ∘ Γ) univ := by
  apply eVariationOn_unit_eq_of_locally_pair_edist_eq
  intro t
  obtain ⟨W, hW, hdist⟩ := hmetric (Γ t)
  exact ⟨Γ ⁻¹' W, hΓ.continuousAt.preimage_mem_nhds hW, fun u hu v hv => hdist _ hu _ hv⟩

/-- Actual path-length distance upgrades a local isometry to a global
nonexpanding map. Completeness and local metric agreement alone are not used
as substitutes for this path-length hypothesis. -/
theorem local_isometry_lipschitz_of_length_distance
    {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]
    (hlength : ∀ x y : X, edist x y = ⨅ Γ : Path x y, eVariationOn Γ univ)
    (f : X → Y)
    (hmetric : ∀ z : X, ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      edist u v = edist (f u) (f v)) : LipschitzWith 1 f := by
  intro x y
  change edist (f x) (f y) ≤ 1 * edist x y
  rw [one_mul, hlength]
  apply le_iInf
  intro Γ
  have hvar := relative_local_isometry_curve_variation id f hmetric Γ Γ.continuous
  calc
    edist (f x) (f y) ≤ eVariationOn (f ∘ Γ) univ := by
      simpa only [Function.comp_apply, Γ.source, Γ.target] using
        eVariationOn.edist_le (f ∘ Γ) (mem_univ (0 : I)) (mem_univ (1 : I))
    _ = eVariationOn Γ univ := by simpa only [Function.id_comp] using hvar.symm

end LowDimensionalTopology.Geometry.Auxiliary.Topology
