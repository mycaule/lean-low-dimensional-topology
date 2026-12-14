module
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalMetricVariation

/-! Local pairwise distance inequalities preserve actual curve variation by
finite subdivision. On a true path-length metric this gives global
nonexpansion, with no local-isometry equality assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

theorem eVariationOn_le_of_pair_edist_le
    {α M N : Type*} [LinearOrder α] [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    (f : α → M) (g : α → N) (s : Set α)
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ edist (g x) (g y)) :
    eVariationOn f s ≤ eVariationOn g s := by
  unfold eVariationOn
  apply iSup_le
  intro p
  apply le_iSup_of_le p
  exact Finset.sum_le_sum (fun i _ => h _ (p.2.property.2 (i + 1)) _ (p.2.property.2 i))

theorem eVariationOn_unit_le_of_locally_pair_edist_le
    {M N : Type*} [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    (f : I → M) (g : I → N)
    (hlocal : ∀ t : I, ∃ W ∈ 𝓝 t, ∀ u ∈ W, ∀ v ∈ W,
      edist (f u) (f v) ≤ edist (g u) (g v)) :
    eVariationOn f univ ≤ eVariationOn g univ := by
  choose W hW hbound using hlocal
  choose V hVW hVo htV using fun t => mem_nhds_iff.mp (hW t)
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hVo (by
      intro x _
      exact mem_iUnion.mpr ⟨x, htV x⟩)
  have hpiece (i : ℕ) : eVariationOn f (Icc (t i) (t (i + 1))) ≤
      eVariationOn g (Icc (t i) (t (i + 1))) := by
    obtain ⟨j, hj⟩ := hcover i
    exact eVariationOn_le_of_pair_edist_le f g _ (fun u hu v hv => hbound j u (hVW j (hj hu))
      v (hVW j (hj hv)))
  have hI : Icc (t 0) (t n) = (univ : Set I) := by
    rw [ht0, hn n le_rfl]
    exact eq_univ_iff_forall.mpr (fun _ => ⟨bot_le, le_top⟩)
  have hf := eVariationOn.sum' f hmono (n := n)
  have hg := eVariationOn.sum' g hmono (n := n)
  rw [hI] at hf hg
  rw [← hf, ← hg]
  exact Finset.sum_le_sum (fun i _ => hpiece i)

/-- Local nonexpansion, with inequalities rather than local-isometry equalities,
becomes actual global nonexpansion when the source has its true length distance. -/
theorem local_nonexpansion_lipschitz_of_length_distance
    {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]
    (hlength : ∀ x y : X, edist x y = ⨅ Γ : Path x y, eVariationOn Γ univ)
    (f : X → Y)
    (hmetric : ∀ z : X, ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      edist (f u) (f v) ≤ edist u v) : LipschitzWith 1 f := by
  intro x y
  change edist (f x) (f y) ≤ 1 * edist x y
  rw [one_mul, hlength]
  apply le_iInf
  intro Γ
  calc
    edist (f x) (f y) ≤ eVariationOn (f ∘ Γ) univ := by
      simpa only [Function.comp_apply, Γ.source, Γ.target] using
        eVariationOn.edist_le (f ∘ Γ) (mem_univ (0 : I)) (mem_univ (1 : I))
    _ ≤ eVariationOn Γ univ := by
      apply eVariationOn_unit_le_of_locally_pair_edist_le
      intro t
      obtain ⟨W, hW, hdist⟩ := hmetric (Γ t)
      exact ⟨Γ ⁻¹' W, Γ.continuous.continuousAt.preimage_mem_nhds hW,
        fun u hu v hv => hdist _ hu _ hv⟩

end LowDimensionalTopology.Geometry.Auxiliary.Topology
