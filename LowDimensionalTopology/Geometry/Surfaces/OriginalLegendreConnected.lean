/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalLegendreIntegralData
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

/-! Connectedness of the concrete Legendre carrier with its original
subspace and one-point-compactification topologies. No complex atlas or
compact analytic realization is assumed. The finite projection is open
and proper; the singleton branch fiber prevents a clopen separation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.Surfaces.Legendre

def cubic (l : LegendreParameter) (z : ℂ) : ℂ := z * (z - 1) * (z - l.val)

theorem continuous_cubic (l : LegendreParameter) : Continuous (cubic l) := by
  unfold cubic
  fun_prop

/-- The actual finite projection on the unchanged affine carrier. -/
def projection (l : LegendreParameter) (a : LegendreAffineCurve l) : ℂ := a.val.1

theorem continuous_projection (l : LegendreParameter) : Continuous (projection l) :=
  continuous_fst.comp continuous_subtype_val

theorem projection_surjective (l : LegendreParameter) : Function.Surjective (projection l) := by
  intro z
  obtain ⟨w, hw⟩ := (Complex.isOpenQuotientMap_pow 2).surjective (cubic l z)
  exact ⟨⟨(z, w), hw⟩, rfl⟩

/-- Openness is inherited from the complex square map by the explicit
fiber-product neighborhoods, including at the branch points. -/
theorem isOpenMap_projection (l : LegendreParameter) : IsOpenMap (projection l) := by
  intro S hS
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨a, ha, rfl⟩
  obtain ⟨U, hU, hUS⟩ :=
    (@mem_nhds_subtype (ℂ × ℂ) inferInstance
      {zw | zw.2 ^ 2 = zw.1 * (zw.1 - 1) * (zw.1 - l.val)} a S).mp (hS.mem_nhds ha)
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hU
  have hsq : (fun w : ℂ => w ^ 2) '' W ∈ 𝓝 (cubic l a.val.1) := by
    change (fun w : ℂ => w ^ 2) '' W ∈
      𝓝 (a.val.1 * (a.val.1 - 1) * (a.val.1 - l.val))
    rw [← a.property]
    exact (Complex.isOpenQuotientMap_pow 2).isOpenMap.image_mem_nhds hW
  have hg : (cubic l) ⁻¹' ((fun w : ℂ => w ^ 2) '' W) ∈ 𝓝 a.val.1 :=
    (continuous_cubic l).continuousAt hsq
  apply Filter.mem_of_superset (inter_mem hV hg)
  intro z hz
  obtain ⟨w, hwW, hw⟩ := hz.2
  let b : LegendreAffineCurve l := ⟨(z, w), hw⟩
  exact ⟨b, hUS (hVW ⟨hz.1, hwW⟩), rfl⟩

private theorem curve_isClosed (l : LegendreParameter) :
    IsClosed {zw : ℂ × ℂ | zw.2 ^ 2 = cubic l zw.1} :=
  isClosed_eq (by fun_prop) ((continuous_cubic l).comp continuous_fst)

/-- Properness follows directly from the cubic equation: bounded finite
coordinates bound the square, hence also the second coordinate. -/
theorem isProperMap_projection (l : LegendreParameter) : IsProperMap (projection l) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_projection l, ?_⟩
  intro K hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_cubic l).continuousOn
  let T : Set (ℂ × ℂ) := {zw | zw.1 ∈ K ∧ zw.2 ^ 2 = cubic l zw.1}
  have hTclosed : IsClosed T :=
    (hK.isClosed.preimage continuous_fst).inter (curve_isClosed l)
  have hTbound : T ⊆ K ×ˢ closedBall (0 : ℂ) (|B| + 1) := by
    intro zw hzw
    refine ⟨hzw.1, ?_⟩
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    have hw : ‖zw.2‖ ^ 2 ≤ B := by
      rw [← norm_pow, hzw.2]
      exact hB zw.1 hzw.1
    have hBa : B ≤ |B| := le_abs_self B
    have hwa := norm_nonneg zw.2
    have hBa0 := abs_nonneg B
    nlinarith
  have hTc : IsCompact T :=
    (hK.prod (isCompact_closedBall (0 : ℂ) (|B| + 1))).of_isClosed_subset hTclosed hTbound
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' ((projection l) ⁻¹' K) = T := by
    ext zw
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ha, a.property⟩
    · intro hzw
      exact ⟨⟨zw, hzw.2⟩, hzw.1, rfl⟩
  rw [he]
  exact hTc

/-- The zero branch has exactly one point, in the original affine carrier. -/
def zeroPoint (l : LegendreParameter) : LegendreAffineCurve l := ⟨(0, 0), by simp⟩

theorem eq_zeroPoint_of_projection_zero (l : LegendreParameter) (a : LegendreAffineCurve l)
    (ha : projection l a = 0) : a = zeroPoint l := by
  apply Subtype.ext
  apply Prod.ext
  · exact ha
  · change a.val.2 = 0
    have hz : a.val.2 ^ 2 = 0 := by
      rw [a.property]
      change a.val.1 = 0 at ha
      rw [ha]
      simp
    exact eq_zero_of_pow_eq_zero hz

/-- Every nonempty clopen set projects onto the entire complex plane. -/
theorem projection_clopen_eq_univ (l : LegendreParameter)
    {S : Set (LegendreAffineCurve l)} (hS : IsClopen S) (hne : S.Nonempty) :
    projection l '' S = univ := by
  have hi : IsClopen (projection l '' S) :=
    ⟨(isProperMap_projection l).isClosedMap S hS.1, isOpenMap_projection l S hS.2⟩
  exact hi.eq_univ (hne.image (projection l))

/-- The actual affine curve is connected before constructing any atlas. -/
theorem affine_connectedSpace (l : LegendreParameter) : ConnectedSpace (LegendreAffineCurve l) := by
  apply connectedSpace_iff_clopen.mpr
  refine ⟨⟨zeroPoint l⟩, ?_⟩
  intro S hS
  by_cases hne : S.Nonempty
  · right
    apply Set.eq_univ_of_forall
    intro a
    by_contra ha
    have hcne : Sᶜ.Nonempty := ⟨a, ha⟩
    have hS0 : (0 : ℂ) ∈ projection l '' S := by
      rw [projection_clopen_eq_univ l hS hne]
      trivial
    have hC0 : (0 : ℂ) ∈ projection l '' Sᶜ := by
      rw [projection_clopen_eq_univ l hS.compl hcne]
      trivial
    obtain ⟨b, hb, hb0⟩ := hS0
    obtain ⟨c, hc, hc0⟩ := hC0
    have he : b = c := (eq_zeroPoint_of_projection_zero l b hb0).trans
      (eq_zeroPoint_of_projection_zero l c hc0).symm
    exact hc (he ▸ hb)
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-- The affine carrier is noncompact because it continuously surjects onto
the complex plane. This also ensures density in its actual compactification. -/
theorem affine_noncompactSpace (l : LegendreParameter) : NoncompactSpace (LegendreAffineCurve l) := by
  apply not_compactSpace_iff.mp
  intro hcompact
  let : CompactSpace (LegendreAffineCurve l) := hcompact
  have hK := isCompact_range (continuous_projection l)
  rw [(projection_surjective l).range_eq] at hK
  exact noncompact_univ ℂ hK

/-- Connectedness of the original one-point compactification, independent
of its subsequently constructed complex atlas. -/
theorem connectedSpace (l : LegendreParameter) : ConnectedSpace (LegendreCompactCurve l) := by
  let : ConnectedSpace (LegendreAffineCurve l) := affine_connectedSpace l
  let : NoncompactSpace (LegendreAffineCurve l) := affine_noncompactSpace l
  infer_instance

end LowDimensionalTopology.Geometry.Surfaces.Legendre
