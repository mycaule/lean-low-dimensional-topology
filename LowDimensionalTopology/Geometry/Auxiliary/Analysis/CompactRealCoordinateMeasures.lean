module

public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

/-! Finite atomless measures obtained from a compact injective real coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal Topology

namespace LowDimensionalTopology.Geometry.Auxiliary
universe u
variable {T : Type u} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]

/-- Pull back Lebesgue measure on a compact coordinate patch and retain the original parameter. -/
def compactRealCoordinateMeasure (K : Set T) (f : K → ℝ) : Measure T :=
  Measure.map (Subtype.val : K → T) (Measure.comap f volume)

theorem compactRealCoordinateMeasure_apply {K : Set T} (hK : IsCompact K)
    {f : K → ℝ} (hf : Continuous f) (hinj : Function.Injective f)
    {S : Set T} (hS : MeasurableSet S) :
    compactRealCoordinateMeasure K f S = volume (f '' ((Subtype.val : K → T) ⁻¹' S)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hemb := (hf.isClosedEmbedding hinj).measurableEmbedding
  rw [compactRealCoordinateMeasure, Measure.map_apply measurable_subtype_coe hS,
    Measure.comap_apply f hinj (fun _ hs => hemb.measurableSet_image.mpr hs) volume
      (measurable_subtype_coe hS)]

theorem compactRealCoordinateMeasure_finite {K : Set T} (hK : IsCompact K)
    {f : K → ℝ} (hf : Continuous f) (hinj : Function.Injective f) :
    compactRealCoordinateMeasure K f univ < ∞ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [compactRealCoordinateMeasure_apply hK hf hinj MeasurableSet.univ, preimage_univ, image_univ]
  have hcompact : IsCompact (range f) := by simpa only [image_univ] using isCompact_univ.image hf
  exact hcompact.measure_lt_top

theorem compactRealCoordinateMeasure_singleton [T1Space T] {K : Set T} (hK : IsCompact K)
    {f : K → ℝ} (hf : Continuous f) (hinj : Function.Injective f) (t : T) :
    compactRealCoordinateMeasure K f {t} = 0 := by
  rw [compactRealCoordinateMeasure_apply hK hf hinj (measurableSet_singleton t)]
  by_cases ht : t ∈ K
  · have he : (Subtype.val : K → T) ⁻¹' {t} = {⟨t, ht⟩} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
    rw [he, image_singleton, measure_singleton]
  · have he : (Subtype.val : K → T) ⁻¹' {t} = ∅ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun h => ht (h ▸ x.property)
    rw [he, image_empty, measure_empty]

omit [TopologicalSpace T] [BorelSpace T] in
theorem compactRealCoordinateMeasure_restrict {K : Set T} (hK : MeasurableSet K) (f : K → ℝ) :
    (compactRealCoordinateMeasure K f).restrict K = compactRealCoordinateMeasure K f := by
  rw [compactRealCoordinateMeasure, Measure.restrict_map measurable_subtype_coe hK]
  have he : (Subtype.val : K → T) ⁻¹' K = univ := by ext x; simp only [mem_preimage, x.property, mem_univ]
  rw [he, Measure.restrict_univ]

section Interval

theorem compactRealCoordinateMeasure_Icc (F : unitInterval → ℝ) (a b u v : unitInterval)
    (huv : u ≤ v) (hsub : Icc u v ⊆ Icc a b) (hF : ContinuousOn F (Icc a b))
    (hmono : StrictMonoOn F (Icc a b) ∨ StrictAntiOn F (Icc a b)) :
    compactRealCoordinateMeasure (Icc a b) (fun t => F t.val) (Icc u v) =
      ENNReal.ofReal |F v - F u| := by
  have hinj : Function.Injective (fun t : Icc a b => F t.val) := by
    intro x y hxy
    apply Subtype.ext
    rcases hmono with hm | hm
    · exact hm.injOn x.property y.property hxy
    · exact hm.injOn x.property y.property hxy
  have hFsub : Continuous (fun t : Icc a b => F t.val) := hF.domRestrict
  rw [compactRealCoordinateMeasure_apply isCompact_Icc hFsub hinj measurableSet_Icc]
  have himg : (fun t : Icc a b => F t.val) '' ((Subtype.val : Icc a b → unitInterval) ⁻¹' Icc u v) =
      F '' Icc u v := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  rw [himg]
  rcases hmono with hm | hm
  · rw [(hF.mono hsub).image_Icc_of_monotoneOn huv (hm.monotoneOn.mono hsub), Real.volume_Icc,
      abs_of_nonneg (sub_nonneg.mpr (hm.monotoneOn (hsub ⟨le_rfl, huv⟩) (hsub ⟨huv, le_rfl⟩) huv))]
  · rw [(hF.mono hsub).image_Icc_of_antitoneOn huv (hm.antitoneOn.mono hsub), Real.volume_Icc,
      abs_of_nonpos (sub_nonpos.mpr (hm.antitoneOn (hsub ⟨le_rfl, huv⟩) (hsub ⟨huv, le_rfl⟩) huv))]
    congr 1
    ring

end Interval
end LowDimensionalTopology.Geometry.Auxiliary
