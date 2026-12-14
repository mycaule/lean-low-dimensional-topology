/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.RegularQuadraticArcRestriction
public import LowDimensionalTopology.Geometry.Teichmuller.NativeSmoothArcPath

/-! Every regular side retains an exact increasing clock into its original
path. Restriction uses the same clock, so actual corner traces survive
finite refinements without a new geometric hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Topology ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- A regular quadratic side with its exact continuous increasing clock
in the supplied original path. -/
def HasActualRegularQuadraticArc {a b : UpperHalfPlane} (φ : ℂ → ℂ)
    (γ : Path a b) (s t : unitInterval) : Prop :=
  ∃ (c : ℝ → ℂ) (σ : unitInterval → unitInterval),
    IsRegularQuadraticArc φ c ∧ Continuous σ ∧ StrictMono σ ∧
      σ 0 = s ∧ σ 1 = t ∧ ∀ u : unitInterval, c (u : ℝ) = (γ (σ u) : ℂ)

private theorem convexComb_strictMono (s t : unitInterval) (hst : s < t) :
    StrictMono (Icc.convexComb s t) := by
  intro u v huv
  change (Icc.convexComb s t u : ℝ) < (Icc.convexComb s t v : ℝ)
  simp only [Icc.coe_convexComb]
  nlinarith [mul_pos (sub_pos.mpr (show (s : ℝ) < t from hst))
    (sub_pos.mpr (show (u : ℝ) < v from huv))]

/-- An actual regular embedded arc with the exact original trace and
endpoints acquires its increasing original-path clock. -/
theorem hasActualRegularQuadraticArc_of_same_trace
    {a b : UpperHalfPlane} {φ : ℂ → ℂ} (γ : Path a b)
    (s t : unitInterval) (hst : s < t) (hγ : InjOn γ (Icc s t))
    (c : ℝ → ℂ) (hc : IsRegularQuadraticArc φ c)
    (hc0 : c 0 = (γ s : ℂ)) (hc1 : c 1 = (γ t : ℂ))
    (htrace : c '' Icc (0 : ℝ) 1 =
      (fun u : unitInterval => (γ u : ℂ)) '' Icc s t) :
    HasActualRegularQuadraticArc φ γ s t := by
  have hupper (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (c u).im := by
    obtain ⟨v, _, hv⟩ := htrace ▸ mem_image_of_mem c hu
    rw [← hv]
    exact (γ v).im_pos
  obtain ⟨δ, _, hδi, hδc⟩ := exists_native_piecewiseSmooth_path_of_complex_arc
    hc.1 hc.2.1 hc0 hc1 hupper
  let G := γ.subpath s t
  have hGi : Function.Injective G := by
    intro u v huv
    have hm (w : unitInterval) : Icc.convexComb s t w ∈ Icc s t := by
      constructor
      · change (s : ℝ) ≤ (Icc.convexComb s t w : ℝ)
        rw [Icc.coe_convexComb]
        nlinarith [mul_nonneg w.property.1
          (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst.le))]
      · change (Icc.convexComb s t w : ℝ) ≤ (t : ℝ)
        rw [Icc.coe_convexComb]
        nlinarith [mul_nonneg (sub_nonneg.mpr w.property.2)
          (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst.le))]
    exact (convexComb_strictMono s t hst).injective (hγ (hm u) (hm v) huv)
  have hδrange : range δ = γ '' Icc s t := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      have hmem : (δ u : ℂ) ∈ c '' Icc (0 : ℝ) 1 :=
        ⟨(u : ℝ), u.property, (hδc u).symm⟩
      rw [htrace] at hmem
      obtain ⟨v, hv, he⟩ := hmem
      exact ⟨v, hv, UpperHalfPlane.coe_injective he⟩
    · rintro ⟨v, hv, rfl⟩
      have hmem : (γ v : ℂ) ∈ c '' Icc (0 : ℝ) 1 :=
        htrace.symm ▸ mem_image_of_mem _ hv
      obtain ⟨u, hu, he⟩ := hmem
      exact ⟨⟨u, hu⟩, UpperHalfPlane.coe_injective ((hδc ⟨u, hu⟩).trans he)⟩
  have htraces : range δ = range G :=
    hδrange.trans (Path.range_subpath_of_le γ s t hst.le).symm
  obtain ⟨ρ, hρ, hρ0, hρ1, hρmono, hEq⟩ :=
    native_injective_same_trace_monotone_reparam δ G hδi hGi htraces
  let σ : unitInterval → unitInterval := Icc.convexComb s t ∘ ρ
  have hσ : Continuous σ := (Icc.continuous_convexComb s t).comp hρ
  have hσmono : StrictMono σ := (convexComb_strictMono s t hst).comp hρmono
  refine ⟨c, σ, hc, hσ, hσmono, ?_, ?_, ?_⟩
  · simp only [σ, Function.comp_apply, hρ0, Icc.convexComb_zero]
  · simp only [σ, Function.comp_apply, hρ1, Icc.convexComb_one]
  · intro u
    have he := congrArg (fun L : Path (γ s) (γ t) => L u) hEq
    exact (hδc u).symm.trans (congrArg UpperHalfPlane.coe he)

/-- Refining the actual original parameter interval restricts the very
same regular side by an increasing affine clock. -/
theorem HasActualRegularQuadraticArc.restrict
    {a b : UpperHalfPlane} {φ : ℂ → ℂ} {γ : Path a b}
    {s t : unitInterval} (h : HasActualRegularQuadraticArc φ γ s t)
    {u v : unitInterval} (hsu : s ≤ u) (huv : u < v) (hvt : v ≤ t) :
    HasActualRegularQuadraticArc φ γ u v := by
  obtain ⟨c, σ, hc, hσ, hσmono, hσ0, hσ1, hpoint⟩ := h
  have hu : u ∈ Icc (σ 0) (σ 1) := by
    rw [hσ0, hσ1]
    exact ⟨hsu, huv.le.trans hvt⟩
  have hv : v ∈ Icc (σ 0) (σ 1) := by
    rw [hσ0, hσ1]
    exact ⟨hsu.trans huv.le, hvt⟩
  obtain ⟨α, _, hα⟩ := intermediate_value_Icc
    (show (0 : unitInterval) ≤ 1 from zero_le_one) hσ.continuousOn hu
  obtain ⟨β, _, hβ⟩ := intermediate_value_Icc
    (show (0 : unitInterval) ≤ 1 from zero_le_one) hσ.continuousOn hv
  have hαβ : α < β := hσmono.lt_iff_lt.mp (by rw [hα, hβ]; exact huv)
  let f : ℝ → ℂ := c ∘ AffineMap.lineMap (α : ℝ) (β : ℝ)
  let ρ : unitInterval → unitInterval := σ ∘ Icc.convexComb α β
  have hf := (hc.restrict α.property.1 hαβ β.property.2).1
  refine ⟨f, ρ, hf, hσ.comp (Icc.continuous_convexComb α β),
    hσmono.comp (convexComb_strictMono α β hαβ), ?_, ?_, ?_⟩
  · simpa only [ρ, Function.comp_apply, Icc.convexComb_zero] using hα
  · simpa only [ρ, Function.comp_apply, Icc.convexComb_one] using hβ
  · intro w
    have he : AffineMap.lineMap (α : ℝ) (β : ℝ) (w : ℝ) =
        (Icc.convexComb α β w : ℝ) := by
      rw [AffineMap.lineMap_apply_ring, Icc.coe_convexComb]
    change c (AffineMap.lineMap (α : ℝ) (β : ℝ) (w : ℝ)) = _
    rw [he]
    exact hpoint (Icc.convexComb α β w)

/-- A side's exact clock in an actual increasing subpath is also an exact
clock in its original path. -/
theorem HasActualRegularQuadraticArc.map_subpath
    {a b : UpperHalfPlane} {φ : ℂ → ℂ} {γ : Path a b}
    {s t : unitInterval} (hst : s < t) {u v : unitInterval}
    (h : HasActualRegularQuadraticArc φ (γ.subpath s t) u v) :
    HasActualRegularQuadraticArc φ γ (Icc.convexComb s t u) (Icc.convexComb s t v) := by
  obtain ⟨c, σ, hc, hσ, hσmono, hσ0, hσ1, hpoint⟩ := h
  refine ⟨c, Icc.convexComb s t ∘ σ, hc,
    (Icc.continuous_convexComb s t).comp hσ,
    (convexComb_strictMono s t hst).comp hσmono, ?_, ?_, ?_⟩
  · exact congrArg (Icc.convexComb s t) hσ0
  · exact congrArg (Icc.convexComb s t) hσ1
  · exact hpoint

end LowDimensionalTopology.Geometry.Teichmuller
