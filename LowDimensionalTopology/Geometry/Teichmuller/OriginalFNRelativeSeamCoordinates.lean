/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffAmbientSeam

/-! The actual relative standard-coordinate seam change. Closed two-sector
tilings imply the strong open-side laws. Conjugating the actual seam
changes by the actual ambient charts retains their exact circle clocks;
the relative map preserves the original standard pants side. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces OAI.Yamabe.Manifolds

/-- A true closed-sector tiling forces the original open side to be
exactly the complement of the opposite closed sector near the seam. -/
theorem two_sector_inside_iff_outside_closed
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (K A : Set X) (U : Set Y)
    (hreg : interior (closure K) = K) (hAK : ∀ z ∈ A, z ∉ K)
    (x : X) (hx : x ∈ e.source)
    (htile : ∀ᶠ z in 𝓝 x,
      (z ∈ closure K ∨ e z ∈ closure U) ∧
        (z ∈ closure K → e z ∈ closure U → z ∈ A)) :
    ∀ᶠ z in 𝓝 x, z ∈ K ↔ e z ∉ closure U := by
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.mp htile
  filter_upwards [hWo.mem_nhds hxW, e.open_source.mem_nhds hx] with z hz hzsource
  constructor
  · intro hzK hze
    exact hAK z ((hW z hz).2 (subset_closure hzK) hze) hzK
  · intro hze
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ closure K := by
      filter_upwards [hWo.mem_nhds hz,
        (e.continuousAt hzsource).eventually (isClosed_closure.isOpen_compl.mem_nhds hze)] with w hw hwe
      exact ((hW w hw).1).resolve_right hwe
    have hi : z ∈ interior (closure K) := mem_interior_iff_mem_nhds.mpr hnear
    rwa [hreg] at hi

/-- The opposite closed-sector complement is the actual target interior;
local openness of the SAME map supplies interior, not merely closure. -/
theorem two_sector_outside_closed_implies_inside
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (K : Set X) (U : Set Y)
    (hreg : interior (closure U) = U) (x : X) (hx : x ∈ e.source)
    (htile : ∀ᶠ z in 𝓝 x, z ∈ closure K ∨ e z ∈ closure U) :
    ∀ᶠ z in 𝓝 x, z ∉ closure K → e z ∈ U := by
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.mp htile
  filter_upwards [hWo.mem_nhds hxW, e.open_source.mem_nhds hx] with z hz hzsource
  intro hzk
  have hnear : ∀ᶠ w in 𝓝 z, e w ∈ closure U := by
    filter_upwards [hWo.mem_nhds hz, isClosed_closure.isOpen_compl.mem_nhds hzk] with w hw hwk
    exact (hW w hw).resolve_left hwk
  have he : LocalHomeomorphismAt e z := ⟨e, hzsource, rfl⟩
  have hi : e z ∈ interior (closure U) :=
    mem_interior_iff_mem_nhds.mpr (he.eventually_iff.mpr hnear)
  rwa [hreg] at hi

/-- Genuine no-overlap on the original interior and coverage by the two
actual closed sectors force both strong side equivalences. -/
theorem two_regular_regions_seam_sides
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (K : Set X) (U : Set Y)
    (hKreg : interior (closure K) = K) (hUopen : IsOpen U)
    (hUreg : interior (closure U) = U) (x : X) (hx : x ∈ e.source)
    (hinside : ∀ᶠ z in 𝓝 x, z ∈ K → e z ∉ closure U)
    (hcover : ∀ᶠ z in 𝓝 x, z ∈ closure K ∨ e z ∈ closure U) :
    ∀ᶠ z in 𝓝 x, (z ∈ K ↔ e z ∉ closure U) ∧ (z ∉ closure K ↔ e z ∈ U) := by
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.mp (hinside.and hcover)
  have hout := two_sector_outside_closed_implies_inside e K U hUreg x hx hcover
  filter_upwards [hWo.mem_nhds hxW, e.open_source.mem_nhds hx, hout] with z hz hzsource hzo
  refine ⟨⟨(hW z hz).1, ?_⟩, ⟨hzo, ?_⟩⟩
  · intro hze
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ closure K := by
      filter_upwards [hWo.mem_nhds hz,
        (e.continuousAt hzsource).eventually (isClosed_closure.isOpen_compl.mem_nhds hze)] with w hw hwe
      exact ((hW w hw).2).resolve_right hwe
    have hi : z ∈ interior (closure K) := mem_interior_iff_mem_nhds.mpr hnear
    rwa [hKreg] at hi
  · intro hze
    have hnear : ∀ᶠ w in 𝓝 z, w ∉ K := by
      filter_upwards [hWo.mem_nhds hz,
        (e.continuousAt hzsource).eventually (hUopen.mem_nhds hze)] with w hw hwe
      intro hwK
      exact (hW w hw).1 hwK (subset_closure hwe)
    have hi : z ∈ interior Kᶜ := mem_interior_iff_mem_nhds.mpr hnear
    simpa only [interior_compl, mem_compl_iff] using hi

/-- The actual seam in its two actual ambient standard coordinates. -/
def standardAmbientSeamChange
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : OpenPartialHomeomorph X ℂ) (Ψ : OpenPartialHomeomorph Y ℂ)
    (e : OpenPartialHomeomorph X Y) : OpenPartialHomeomorph ℂ ℂ := Φ.symm.trans (e.trans Ψ)

/-- Whole circle clock squares retain their exact actual values and
actual source membership in the conjugated ambient partial change. -/
theorem standardAmbientSeamChange_circle
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : OpenPartialHomeomorph X ℂ) (Ψ : OpenPartialHomeomorph Y ℂ)
    (e : OpenPartialHomeomorph X Y)
    (f : Circle → X) (g : Circle → Y) (c d : Circle → ℂ) (h : Circle ≃ₜ Circle)
    (hΦsource : ∀ v, f v ∈ Φ.source) (hesource : ∀ v, f v ∈ e.source)
    (hΨsource : ∀ v, g v ∈ Ψ.source)
    (hΦ : ∀ v, Φ (f v) = c v) (hΨ : ∀ v, Ψ (g v) = d v)
    (he : ∀ v, e (f v) = g (h v)) (v : Circle) :
    c v ∈ (standardAmbientSeamChange Φ Ψ e).source ∧
      standardAmbientSeamChange Φ Ψ e (c v) = d (h v) := by
  have hinv : Φ.symm (c v) = f v := by
    rw [← hΦ, Φ.left_inv (hΦsource v)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← hΦ]
    exact Φ.map_source (hΦsource v)
  · change Φ.symm (c v) ∈ e.source ∧ e (Φ.symm (c v)) ∈ Ψ.source
    rw [hinv, he]
    exact ⟨hesource v, hΨsource (h v)⟩
  · change Ψ (e (Φ.symm (c v))) = _
    rw [hinv, he, hΨ]

/-- A local analytic reference sheet need only agree with the actual
boundary map near the specified parameter, not on the entire circle. -/
theorem standardAmbientSeamChange_circle_germ
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : OpenPartialHomeomorph X ℂ) (Ψ : OpenPartialHomeomorph Y ℂ)
    (e : OpenPartialHomeomorph X Y)
    (f : Circle → X) (g : Circle → Y) (c d : Circle → ℂ) (h : Circle ≃ₜ Circle)
    (hΦsource : ∀ v, f v ∈ Φ.source) (hΨsource : ∀ v, g v ∈ Ψ.source)
    (hΦ : ∀ v, Φ (f v) = c v) (hΨ : ∀ v, Ψ (g v) = d v)
    (v₀ : Circle) (he : ∀ᶠ v in 𝓝 v₀, f v ∈ e.source ∧ e (f v) = g (h v)) :
    ∀ᶠ v in 𝓝 v₀, c v ∈ (standardAmbientSeamChange Φ Ψ e).source ∧
      standardAmbientSeamChange Φ Ψ e (c v) = d (h v) := by
  filter_upwards [he] with v hv
  have hinv : Φ.symm (c v) = f v := by rw [← hΦ, Φ.left_inv (hΦsource v)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← hΦ]
    exact Φ.map_source (hΦsource v)
  · change Φ.symm (c v) ∈ e.source ∧ e (Φ.symm (c v)) ∈ Ψ.source
    rw [hinv, hv.2]
    exact ⟨hv.1, hΨsource (h v)⟩
  · change Ψ (e (Φ.symm (c v))) = _
    rw [hinv, hv.2, hΨ]

/-- Actual ambient IsImage squares transport the SAME two open-side
laws to the original standard coordinates. -/
theorem standardAmbientSeamChange_sides
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : OpenPartialHomeomorph X ℂ) (Ψ : OpenPartialHomeomorph Y ℂ)
    (e : OpenPartialHomeomorph X Y) (K : Set X) (U : Set Y) (P C : Set ℂ)
    (hK : Φ.IsImage K P) (hKc : Φ.IsImage (closure K) C)
    (hU : Ψ.IsImage U P) (hUc : Ψ.IsImage (closure U) C)
    (x : ℂ) (hx : x ∈ (standardAmbientSeamChange Φ Ψ e).source)
    (hside : ∀ᶠ z in 𝓝 (Φ.symm x),
      (z ∈ K ↔ e z ∉ closure U) ∧ (z ∉ closure K ↔ e z ∈ U)) :
    ∀ᶠ z in 𝓝 x,
      (z ∈ P ↔ standardAmbientSeamChange Φ Ψ e z ∉ C) ∧
      (z ∉ C ↔ standardAmbientSeamChange Φ Ψ e z ∈ P) := by
  have ht := (Φ.symm.continuousAt hx.1).tendsto.eventually hside
  filter_upwards [ht, (standardAmbientSeamChange Φ Ψ e).open_source.mem_nhds hx] with z hz hzs
  have hk := hK (Φ.symm.map_source hzs.1)
  have hkc := hKc (Φ.symm.map_source hzs.1)
  rw [Φ.right_inv hzs.1] at hk hkc
  have hu := hU hzs.2.2
  have huc := hUc hzs.2.2
  exact ⟨hk.trans (hz.1.trans (not_congr huc).symm), (not_congr hkc).trans (hz.2.trans hu.symm)⟩

/-- The SAME relative actual standard change, with no reselection of
charts or circle parameters. -/
def relativeStandardSeamChange (R T : OpenPartialHomeomorph ℂ ℂ) :
    OpenPartialHomeomorph ℂ ℂ := R.symm.trans T

/-- Its exact boundary clock is the inverse reference clock followed by
the actual target clock, including every original circle point. -/
theorem relativeStandardSeamChange_circle
    (R T : OpenPartialHomeomorph ℂ ℂ) (c d : Circle → ℂ)
    (hR hT : Circle ≃ₜ Circle)
    (hRs : ∀ v, c v ∈ R.source) (hTs : ∀ v, c v ∈ T.source)
    (hRp : ∀ v, R (c v) = d (hR v)) (hTp : ∀ v, T (c v) = d (hT v))
    (v : Circle) :
    d v ∈ (relativeStandardSeamChange R T).source ∧
      relativeStandardSeamChange R T (d v) = d ((hR.symm.trans hT) v) := by
  have hinv : R.symm (d v) = c (hR.symm v) := by
    have he := hRp (hR.symm v)
    rw [hR.apply_symm_apply] at he
    rw [← he, R.left_inv (hRs (hR.symm v))]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hh := R.map_source (hRs (hR.symm v))
    rw [hRp, hR.apply_symm_apply] at hh
    exact hh
  · change R.symm (d v) ∈ T.source
    rw [hinv]
    exact hTs (hR.symm v)
  · change T (R.symm (d v)) = _
    rw [hinv, hTp]
    rfl

/-- Local source and target sheets give the actual relative boundary
clock on a full circle-parameter neighborhood of the selected point. -/
theorem relativeStandardSeamChange_circle_germ
    (R T : OpenPartialHomeomorph ℂ ℂ) (c d : Circle → ℂ)
    (hR hT : Circle ≃ₜ Circle) (v₀ : Circle)
    (hRlocal : ∀ᶠ v in 𝓝 (hR.symm v₀), c v ∈ R.source ∧ R (c v) = d (hR v))
    (hTlocal : ∀ᶠ v in 𝓝 (hR.symm v₀), c v ∈ T.source ∧ T (c v) = d (hT v)) :
    ∀ᶠ v in 𝓝 v₀, d v ∈ (relativeStandardSeamChange R T).source ∧
      relativeStandardSeamChange R T (d v) = d ((hR.symm.trans hT) v) := by
  filter_upwards [hR.symm.continuous.continuousAt.eventually hRlocal,
    hR.symm.continuous.continuousAt.eventually hTlocal] with v hrv htv
  have hinv : R.symm (d v) = c (hR.symm v) := by
    have he := hrv.2
    rw [hR.apply_symm_apply] at he
    rw [← he, R.left_inv hrv.1]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hh := R.map_source hrv.1
    rw [hrv.2, hR.apply_symm_apply] at hh
    exact hh
  · change R.symm (d v) ∈ T.source
    rw [hinv]
    exact htv.1
  · change T (R.symm (d v)) = _
    rw [hinv, htv.2]
    rfl

/-- Two genuine seam side flips make the relative actual map preserve
the original standard pants side near the SAME right-cuff point. -/
theorem relativeStandardSeamChange_preserves_side
    (R T : OpenPartialHomeomorph ℂ ℂ) (P C : Set ℂ)
    (x : ℂ) (hx : x ∈ (relativeStandardSeamChange R T).source)
    (hR : ∀ᶠ z in 𝓝 (R.symm x), z ∉ C ↔ R z ∈ P)
    (hT : ∀ᶠ z in 𝓝 (R.symm x), z ∉ C ↔ T z ∈ P) :
    ∀ᶠ z in 𝓝 x, z ∈ P ↔ relativeStandardSeamChange R T z ∈ P := by
  have hr := (R.symm.continuousAt hx.1).tendsto.eventually hR
  have ht := (R.symm.continuousAt hx.1).tendsto.eventually hT
  filter_upwards [hr, ht, R.open_target.mem_nhds hx.1] with z hzr hzt hz
  have hh := hzr.symm.trans hzt
  change z ∈ P ↔ T (R.symm z) ∈ P
  simpa only [R.right_inv hz] using hh

end LowDimensionalTopology.Geometry.Teichmuller
