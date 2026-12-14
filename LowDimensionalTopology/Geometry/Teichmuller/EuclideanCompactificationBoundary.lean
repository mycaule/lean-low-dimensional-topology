/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Separation.Hausdorff

/-! The remainder of a compactification of a Euclidean space of dimension at least two. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- Outside a bounded closed ball the radial coordinates have connected domain. -/
theorem isPreconnected_exterior_of_one_lt_rank
    (h : 1 < Module.rank ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {x : E | R < ‖x‖} := by
  let g : ℝ × E → E := fun p => p.1 • p.2
  have he : g '' (Ioi R ×ˢ sphere (0 : E) 1) = {x : E | R < ‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
      have hr' : R < r := hr
      have hy' : ‖y‖ = 1 := by simpa using hy
      change R < ‖r • y‖
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (hR.trans_lt hr'), hy', mul_one]
    · intro hx
      have hx' := (hR.trans_lt (show R < ‖x‖ from hx)).ne'
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, smul_inv_smul₀ hx' x⟩
      simp [norm_smul, inv_mul_cancel₀ hx']
  rw [← he]
  exact (isPreconnected_Ioi.prod (isPreconnected_sphere h 0 1)).image g
    (continuous_fst.smul continuous_snd).continuousOn

omit [NormedSpace ℝ E] in
/-- Each point added by a compactification is approached from beyond any
fixed bounded set in the original parametrization. -/
theorem remainder_subset_closure_exterior [ProperSpace E] {f : E → Y}
    (hf : Continuous f) (R : ℝ) :
    closure (range f) \ range f ⊆ closure (f '' {x : E | R < ‖x‖}) := by
  rintro y ⟨hy, hn⟩
  have ho := ((isCompact_closedBall (0 : E) R).image hf).isClosed.isOpen_compl
  apply closure_mono _ (ho.inter_closure (t := range f) ⟨fun h => hn (image_subset_range _ _ h), hy⟩)
  rintro _ ⟨hx, x, rfl⟩
  exact ⟨x, lt_of_not_ge (fun h => hx (mem_image_of_mem _ (by simpa using h))), rfl⟩

/-- A compactification of a Euclidean space of dimension at least two has
a connected remainder whenever it is nonempty. This uses no manifold structure
at the newly added points. -/
theorem isPreconnected_compactification_remainder [ProperSpace E]
    (h : 1 < Module.rank ℝ E) {f : E → Y}
    (hf : IsEmbedding f) (hc : IsCompact (closure (range f)))
    (hk : IsCompact (closure (range f) \ range f)) :
    IsPreconnected (closure (range f) \ range f) := by
  let K := closure (range f) \ range f
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro u v hu hv hsub hdis
  have hd : Disjoint (K ∩ u) (K ∩ v) := disjoint_left.mpr fun x hx hy =>
    notMem_empty x (hdis ▸ (show x ∈ K ∩ (u ∩ v) from ⟨hx.1, hx.2, hy.2⟩))
  obtain ⟨U, V, hU, hV, hku, hkv, huv⟩ := SeparatedNhds.of_isCompact_isCompact
    (hk.inter_right hu) (hk.inter_right hv) hd
  have hcov : K ⊆ U ∪ V := by
    intro y hy
    exact (hsub hy).imp (fun h => hku ⟨hy, h⟩) (fun h => hkv ⟨hy, h⟩)
  let B := closure (range f) \ (U ∪ V)
  have hB : B ⊆ range f := by
    rintro y ⟨hy, hn⟩
    exact of_not_not fun h' => hn (hcov ⟨hy, h'⟩)
  have hcB : IsCompact (f ⁻¹' B) := hf.isCompact_iff.mpr (by
    rw [image_preimage_eq_of_subset hB]
    exact hc.diff (hU.union hV))
  obtain ⟨r, hr⟩ := hcB.exists_bound_of_continuousOn continuousOn_id
  let W := f '' {x : E | max r 0 < ‖x‖}
  have hw : W ⊆ U ∪ V := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra h'
    exact (not_le_of_gt (show max r 0 < ‖x‖ from hx))
      ((hr x ⟨subset_closure (mem_range_self x), h'⟩).trans (le_max_left _ _))
  have hp : IsPreconnected W :=
    (isPreconnected_exterior_of_one_lt_rank h (le_max_right r 0)).image f hf.continuous.continuousOn
  have ht : K ⊆ closure W := remainder_subset_closure_exterior hf.continuous _
  rcases isPreconnected_iff_subset_of_disjoint.mp hp U V hU hV hw
      (by rw [huv.inter_eq, inter_empty]) with he | he
  · left
    intro y hy
    have hn : y ∈ Vᶜ :=
      closure_minimal (show W ⊆ Vᶜ from fun _ h => disjoint_left.mp huv (he h))
        hV.isClosed_compl (ht hy)
    exact (hsub hy).resolve_right fun hyv => hn (hkv ⟨hy, hyv⟩)
  · right
    intro y hy
    have hn : y ∈ Uᶜ :=
      closure_minimal (show W ⊆ Uᶜ from fun _ h => disjoint_left.mp huv.symm (he h))
        hU.isClosed_compl (ht hy)
    exact (hsub hy).resolve_left fun hyu => hn (hku ⟨hy, hyu⟩)

end LowDimensionalTopology.Geometry.Teichmuller
