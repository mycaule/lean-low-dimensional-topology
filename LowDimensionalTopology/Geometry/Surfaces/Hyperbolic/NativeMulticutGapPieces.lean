module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutCrossingPeriodData
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicPantsDecomposition

/-! Every literal open crossing gap lies in one original complementary
component. Its closed segment retains the original frontier endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

private theorem interval_gap_component
    {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) (hf : Continuous f)
    (K : Set Y) {a b : ℝ} (hab : a < b)
    (hgap : ∀ t ∈ Ioo a b, f t ∉ K) :
    f '' Ioo a b ⊆ connectedComponentIn Kᶜ (f ((a + b) / 2)) := by
  apply (isPreconnected_Ioo.image f hf.continuousOn).subset_connectedComponentIn
  · exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hgap t ht

private theorem closed_interval_gap_component
    {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) (hf : Continuous f)
    (K : Set Y) {a b : ℝ} (hab : a < b)
    (hgap : ∀ t ∈ Ioo a b, f t ∉ K) :
    f '' Icc a b ⊆ closure (connectedComponentIn Kᶜ (f ((a + b) / 2))) := by
  have h : f '' Icc a b ⊆ closure (f '' Ioo a b) := by
    rw [← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image hf
  exact h.trans (closure_mono (interval_gap_component f hf K hab hgap))

private theorem interval_gap_frontier_endpoints
    {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) (hf : Continuous f)
    (K : Set Y) {a b : ℝ} (hab : a < b)
    (hgap : ∀ t ∈ Ioo a b, f t ∉ K) (ha : f a ∈ K) (hb : f b ∈ K) :
    f a ∈ frontier (connectedComponentIn Kᶜ (f ((a + b) / 2))) ∧
      f b ∈ frontier (connectedComponentIn Kᶜ (f ((a + b) / 2))) := by
  have h := closed_interval_gap_component f hf K hab hgap
  constructor
  · refine ⟨h ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, ?_⟩
    intro hmem
    exact connectedComponentIn_subset Kᶜ _ (interior_subset hmem) ha
  · refine ⟨h ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ?_⟩
    intro hmem
    exact connectedComponentIn_subset Kᶜ _ (interior_subset hmem) hb

namespace NativeMulticutCrossingPeriodData
open Hyperbolic

variable {ι : Type*} {X : Type} [TopologicalSpace X] {p : ℍ → X}
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    {Z : ι → Set X} {reference : ι → Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

def gapMiddle (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n) (i : Fin n) : ℝ :=
  (d.cuts i.castSucc + d.cuts i.succ) / 2

theorem gapMiddle_mem (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n) (i : Fin n) :
    d.gapMiddle i ∈ Ioo (d.cuts i.castSucc) (d.cuts i.succ) := by
  have h := d.cuts.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  dsimp only [gapMiddle]
  constructor <;> linarith

def gapPiece (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n) (i : Fin n) : Set X :=
  connectedComponentIn (⋃ j, Z j)ᶜ (p (d.clock (d.gapMiddle i)))

def liftedGapPiece (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n) (i : Fin n) : Set ℍ :=
  connectedComponentIn (p ⁻¹' ⋃ j, Z j)ᶜ (d.clock (d.gapMiddle i))

theorem crossing_projection_mem (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n)
    (i : Fin (n + 1)) : p (d.clock (d.cuts i)) ∈ ⋃ j, Z j := by
  apply mem_iUnion.mpr
  refine ⟨d.label i, ?_⟩
  rw [← d.trace i]
  exact mem_image_of_mem p (d.crossing i)

theorem gapPiece_mem (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n) (i : Fin n) :
    d.gapPiece i ∈ geodesicComplementComponents (range Z) := by
  refine ⟨p (d.clock (d.gapMiddle i)), ?_, ?_⟩
  · simpa only [sUnion_range, mem_compl_iff] using d.gap i _ (d.gapMiddle_mem i)
  · simp only [gapPiece, sUnion_range]

theorem gap_image_subset (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n)
    (hp : Continuous p) (i : Fin n) :
    (p ∘ d.clock) '' Ioo (d.cuts i.castSucc) (d.cuts i.succ) ⊆ d.gapPiece i :=
  interval_gap_component (p ∘ d.clock) (hp.comp d.geodesic.1.continuous) _
    (d.cuts.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (d.gap i)

theorem closed_gap_image_subset_closure
    (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n)
    (hp : Continuous p) (i : Fin n) :
    (p ∘ d.clock) '' Icc (d.cuts i.castSucc) (d.cuts i.succ) ⊆ closure (d.gapPiece i) :=
  closed_interval_gap_component (p ∘ d.clock) (hp.comp d.geodesic.1.continuous) _
    (d.cuts.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (d.gap i)

theorem gap_endpoints_mem_frontier
    (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n)
    (hp : Continuous p) (i : Fin n) :
    p (d.clock (d.cuts i.castSucc)) ∈ frontier (d.gapPiece i) ∧
      p (d.clock (d.cuts i.succ)) ∈ frontier (d.gapPiece i) :=
  interval_gap_frontier_endpoints (p ∘ d.clock) (hp.comp d.geodesic.1.continuous) _
    (d.cuts.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (d.gap i)
    (d.crossing_projection_mem i.castSucc) (d.crossing_projection_mem i.succ)

theorem lifted_gap_image_subset
    (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n) (i : Fin n) :
    d.clock '' Ioo (d.cuts i.castSucc) (d.cuts i.succ) ⊆ d.liftedGapPiece i :=
  interval_gap_component d.clock d.geodesic.1.continuous _
    (d.cuts.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (d.gap i)

theorem closed_lifted_gap_image_subset_closure
    (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n) (i : Fin n) :
    d.clock '' Icc (d.cuts i.castSucc) (d.cuts i.succ) ⊆ closure (d.liftedGapPiece i) :=
  closed_interval_gap_component d.clock d.geodesic.1.continuous _
    (d.cuts.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (d.gap i)

theorem lifted_gap_endpoints_mem_frontier
    (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n) (i : Fin n) :
    d.clock (d.cuts i.castSucc) ∈ frontier (d.liftedGapPiece i) ∧
      d.clock (d.cuts i.succ) ∈ frontier (d.liftedGapPiece i) :=
  interval_gap_frontier_endpoints d.clock d.geodesic.1.continuous _
    (d.cuts.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (d.gap i)
    (d.crossing_projection_mem i.castSucc) (d.crossing_projection_mem i.succ)

end NativeMulticutCrossingPeriodData
end LowDimensionalTopology.Geometry.Surfaces
