module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Tactic.FunProp

/-!
# Integration over finite covers away from null singularities

A countable measurable partition of the base has exactly `d` disjoint sheets
over every piece. The union is only required almost everywhere, so a finite set
of cone points may be omitted. The pushforward identity is proved from area
preservation on each individual sheet. For Hausdorff area, that local condition
is proved from actual isometries of the sheet pieces.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold

universe uX uY uF

variable {X : Type uX} {Y : Type uY} [MeasurableSpace X] [MeasurableSpace Y]

/-- The measurable pieces of a degree `d` covering. Both covers are allowed to
miss null sets, in particular the finite branch and cone loci. -/
structure FiniteSheetedPartition (d : ℕ) (μ : Measure X) (ν : Measure Y) where
  base : ℕ → Set Y
  sheet : ℕ → Fin d → Set X
  measurable_base : ∀ n, MeasurableSet (base n)
  measurable_sheet : ∀ n i, MeasurableSet (sheet n i)
  disjoint_base : Pairwise (fun n m => Disjoint (base n) (base m))
  disjoint_sheet : Pairwise (fun k l : ℕ × Fin d => Disjoint (sheet k.1 k.2) (sheet l.1 l.2))
  cover_base : ∀ᵐ y ∂ν, ∃ n, y ∈ base n
  cover_sheet : ∀ᵐ x ∂μ, ∃ n i, x ∈ sheet n i

/-- The only measure-theoretic hypothesis on an individual sheet is local
area preservation, rather than the desired global degree formula. -/
structure FiniteSheetedMeasureCover (d : ℕ) (μ : Measure X) (ν : Measure Y)
    (π : X → Y) extends FiniteSheetedPartition d μ ν where
  measurable_projection : Measurable π
  map_sheet : ∀ n i, Measure.map π (μ.restrict (sheet n i)) = ν.restrict (base n)

namespace FiniteSheetedPartition

variable {d : ℕ} {μ : Measure X} {ν : Measure Y}

theorem source_eq_sum (C : FiniteSheetedPartition d μ ν) :
    μ = Measure.sum (fun k : ℕ × Fin d => μ.restrict (C.sheet k.1 k.2)) := by
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ k : ℕ × Fin d, C.sheet k.1 k.2 := by
    filter_upwards [C.cover_sheet] with x hx
    obtain ⟨n, i, hi⟩ := hx
    exact mem_iUnion.mpr ⟨(n, i), hi⟩
  exact (Measure.restrict_eq_self_of_ae_mem hcover).symm.trans
    (Measure.restrict_iUnion C.disjoint_sheet (fun k => C.measurable_sheet k.1 k.2))

theorem base_eq_sum (C : FiniteSheetedPartition d μ ν) :
    ν = Measure.sum (fun n => ν.restrict (C.base n)) := by
  have hcover : ∀ᵐ y ∂ν, y ∈ ⋃ n, C.base n := by
    filter_upwards [C.cover_base] with y hy
    exact mem_iUnion.mpr hy
  exact (Measure.restrict_eq_self_of_ae_mem hcover).symm.trans
    (Measure.restrict_iUnion C.disjoint_base C.measurable_base)

end FiniteSheetedPartition

namespace FiniteSheetedMeasureCover

variable {d : ℕ} {μ : Measure X} {ν : Measure Y} {π : X → Y}

/-- Adding the locally preserved areas proves the covering degree formula. -/
theorem map_eq_degree_smul (C : FiniteSheetedMeasureCover d μ ν π) :
    Measure.map π μ = (d : ℝ≥0∞) • ν := by
  have hm := C.toFiniteSheetedPartition.source_eq_sum
  calc
    Measure.map π μ = Measure.map π
        (Measure.sum (fun k : ℕ × Fin d => μ.restrict (C.sheet k.1 k.2))) :=
      congrArg (Measure.map π) hm
    _ = Measure.sum (fun k : ℕ × Fin d =>
        Measure.map π (μ.restrict (C.sheet k.1 k.2))) :=
      Measure.map_sum C.measurable_projection.aemeasurable
    _ = Measure.sum (fun k : ℕ × Fin d => ν.restrict (C.base k.1)) := by
      congr 1
      funext k
      exact C.map_sheet k.1 k.2
    _ = (d : ℝ≥0∞) • ν := by
      rw [← Measure.sum_sum (fun n (_ : Fin d) => ν.restrict (C.base n))]
      ext t ht
      simp only [Measure.sum_apply _ ht, tsum_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.tsum_mul_left]
      have hb : ν t = ∑' n, ν.restrict (C.base n) t := by
        have h := congrArg (fun m : Measure Y => m t) C.toFiniteSheetedPartition.base_eq_sum
        simpa only [Measure.sum_apply _ ht] using h
      simpa only [smul_apply, smul_eq_mul] using congrArg ((d : ℝ≥0∞) * ·) hb.symm

/-- Pulling back an integrable density multiplies its integral by the degree. -/
theorem integral_comp (C : FiniteSheetedMeasureCover d μ ν π)
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Y → F) (hf : Integrable f ν) :
    (∫ x, f (π x) ∂μ) = (d : ℝ) • ∫ y, f y ∂ν := by
  have hfm : Integrable f (Measure.map π μ) := by
    rw [C.map_eq_degree_smul]
    exact hf.smul_measure (by simp)
  rw [← integral_map C.measurable_projection.aemeasurable hfm.aestronglyMeasurable,
    C.map_eq_degree_smul, integral_smul_measure]
  simp

end FiniteSheetedMeasureCover

/-- Removing finitely many singular points does not change an atomless area. -/
theorem restrict_compl_finite_eq (μ : Measure X) [NullSingletonClass μ]
    {s : Set X} (hs : s.Finite) : μ.restrict sᶜ = μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.mpr (by simpa using hs.measure_zero μ)

section Hausdorff

variable [EMetricSpace X] [BorelSpace X] [EMetricSpace Y] [BorelSpace Y]

/-- An isometry on one measurable sheet preserves its Hausdorff area. -/
theorem map_restrict_hausdorff_of_isometry (q : ℝ) (hq : 0 ≤ q)
    (π : X → Y) (hπ : Measurable π) (s : Set X) (t : Set Y)
    (hi : Isometry (fun x : s => π x)) (hr : π '' s = t) :
    Measure.map π ((μH[q] : Measure X).restrict s) = (μH[q] : Measure Y).restrict t := by
  have hcoe : Measure.map (Subtype.val : s → X) (μH[q] : Measure s) =
      (μH[q] : Measure X).restrict s := by
    simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
      (isometry_subtype_coe (s := s)).map_hausdorffMeasure (Or.inl hq)
  rw [← hcoe, Measure.map_map hπ measurable_subtype_coe]
  have hrange : Set.range (fun x : s => π x) = t := by
    rw [← hr]
    simpa only [Function.comp_def, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
      Set.range_comp π (Subtype.val : s → X)
  exact (hi.map_hausdorffMeasure (Or.inl hq)).trans (by rw [hrange])

/-- Local isometric sheets supply the area-preservation hypotheses; the global
covering integral formula is therefore a theorem for these concrete pieces. -/
def FiniteSheetedMeasureCover.ofIsometricPieces (d : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (π : X → Y) (hπ : Measurable π)
    (C : FiniteSheetedPartition d (μH[q] : Measure X) (μH[q] : Measure Y))
    (hi : ∀ n i, Isometry (fun x : C.sheet n i => π x))
    (hr : ∀ n i, π '' C.sheet n i = C.base n) :
    FiniteSheetedMeasureCover d (μH[q] : Measure X) (μH[q] : Measure Y) π where
  toFiniteSheetedPartition := C
  measurable_projection := hπ
  map_sheet n i := map_restrict_hausdorff_of_isometry q hq π hπ _ _ (hi n i) (hr n i)

end Hausdorff

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold
