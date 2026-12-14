module

public import LowDimensionalTopology.Statements.Quasiconformal.FiniteBoundaryGreen
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The actual finite C1 boundary trace

Every prescribed parameter piece has continuous velocity and zero planar
area. The given winding conditions therefore identify the total winding with
the domain indicator almost everywhere, without a replacement boundary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Complex
open scoped MeasureTheory

namespace LowDimensionalTopology.Geometry.Quasiconformal

open LowDimensionalTopology.Unproved.Quasiconformal

theorem jordanLoop_piece_lt (γ : PiecewiseC1JordanLoop) (i : Fin γ.pieceCount) :
    γ.partition i.castSucc < γ.partition i.succ :=
  γ.partition_strictMono i.castSucc_lt_succ

theorem jordanLoop_piece_deriv_continuous (γ : PiecewiseC1JordanLoop)
    (i : Fin γ.pieceCount) :
    ContinuousOn
      (derivWithin γ.path.extend (Icc (γ.partition i.castSucc) (γ.partition i.succ)))
      (Icc (γ.partition i.castSucc) (γ.partition i.succ)) :=
  (γ.smooth_piece i).continuousOn_derivWithin
    (uniqueDiffOn_Icc (jordanLoop_piece_lt γ i)) le_rfl

/-- Every original path parameter belongs to one of its specified C1 pieces. -/
theorem jordanLoop_parameter_mem_piece (γ : PiecewiseC1JordanLoop)
    (t : unitInterval) :
    ∃ i : Fin γ.pieceCount,
      (t : ℝ) ∈ Icc (γ.partition i.castSucc) (γ.partition i.succ) := by
  classical
  have hn := γ.pieceCount_pos
  by_cases ht : (t : ℝ) = 1
  · let i : Fin γ.pieceCount := ⟨γ.pieceCount - 1, by omega⟩
    have hi : i.succ = Fin.last γ.pieceCount := by
      apply Fin.ext
      dsimp only [i, Fin.val_succ, Fin.val_last]
      omega
    refine ⟨i, ?_, ?_⟩
    · rw [ht, ← γ.partition_finish]
      exact γ.partition_strictMono.monotone (Fin.le_last _)
    · rw [ht, hi, γ.partition_finish]
  · let s : Finset (Fin (γ.pieceCount + 1)) :=
      Finset.univ.filter fun k => γ.partition k ≤ (t : ℝ)
    have hs : s.Nonempty := by
      refine ⟨0, ?_⟩
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, γ.partition_start]
      exact t.2.1
    obtain ⟨k, hk, hmax⟩ := s.exists_max_image id hs
    have hk_le : γ.partition k ≤ (t : ℝ) := (Finset.mem_filter.mp hk).2
    have hk_last : k ≠ Fin.last γ.pieceCount := by
      intro heq
      rw [heq, γ.partition_finish] at hk_le
      exact ht (le_antisymm t.2.2 hk_le)
    have hk_lt : k.val < γ.pieceCount := by
      have hk_bound := k.isLt
      have hk_ne : k.val ≠ γ.pieceCount := by
        intro h
        exact hk_last (Fin.ext h)
      omega
    let i : Fin γ.pieceCount := ⟨k.val, hk_lt⟩
    have hi : i.castSucc = k := by apply Fin.ext; rfl
    refine ⟨i, by simpa only [hi] using hk_le, ?_⟩
    by_contra hle
    have his : i.succ ∈ s := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (lt_of_not_ge hle).le
    have hki := hmax i.succ his
    change i.val + 1 ≤ k.val at hki
    dsimp only [i] at hki
    omega

/-- A C1 curve piece has zero actual planar Lebesgue measure. -/
theorem volume_c1_curve_piece {c : ℝ → ℂ} {a b : ℝ}
    (hc : ContDiffOn ℝ 1 c (Icc a b)) :
    volume (c '' Icc a b) = 0 := by
  have hH : (μH[(Module.finrank ℝ ℂ : ℝ)] : Measure ℝ) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (by norm_num)
  have hnull : (μH[(Module.finrank ℝ ℂ : ℝ)] : Measure ℂ) (c '' Icc a b) = 0 :=
    (hc.differentiableOn one_ne_zero).hausdorffMeasure_image_eq_zero
      (by positivity) (by rw [hH]; simp)
  exact (Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure ℂ)
    (μH[(Module.finrank ℝ ℂ : ℝ)] : Measure ℂ)) hnull

/-- The full original piecewise C1 loop trace has zero planar area. -/
theorem volume_jordanLoop_trace (γ : PiecewiseC1JordanLoop) :
    volume (Set.range γ.path) = 0 := by
  have hsub : Set.range γ.path ⊆
      ⋃ i : Fin γ.pieceCount,
        γ.path.extend '' Icc (γ.partition i.castSucc) (γ.partition i.succ) := by
    rintro z ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := jordanLoop_parameter_mem_piece γ t
    exact mem_iUnion_of_mem i ⟨t, hi, γ.path.extend_extends' t⟩
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun i => volume_c1_curve_piece (γ.smooth_piece i)

theorem finiteBoundary_extend_mem_frontier {D : Set ℂ} {m : ℕ}
    {γ : Fin m → PiecewiseC1JordanLoop} (hb : IsPositiveFiniteJordanBoundary D γ)
    (j : Fin m) (t : ℝ) : (γ j).path.extend t ∈ frontier D := by
  rw [hb.1]
  apply mem_iUnion_of_mem j
  rw [← (γ j).path.extend_range]
  exact mem_range_self t

/-- Every actual boundary integrand is interval integrable for a continuous
function on a neighborhood of the prescribed closure. -/
theorem finiteBoundary_integrands_integrable {D U : Set ℂ} {m : ℕ}
    {γ : Fin m → PiecewiseC1JordanLoop} (hb : IsPositiveFiniteJordanBoundary D γ)
    (hDU : closure D ⊆ U) {f : ℂ → ℂ} (hf : ContinuousOn f U)
    (j : Fin m) (i : Fin (γ j).pieceCount) :
    IntervalIntegrable (jordanLoopDzIntegrand (γ j) f i) volume
        ((γ j).partition i.castSucc) ((γ j).partition i.succ) ∧
      IntervalIntegrable (jordanLoopDbarIntegrand (γ j) f i) volume
        ((γ j).partition i.castSucc) ((γ j).partition i.succ) := by
  have hcomp : ContinuousOn (fun t : ℝ => f ((γ j).path.extend t))
      (Icc ((γ j).partition i.castSucc) ((γ j).partition i.succ)) :=
    hf.comp (γ j).path.continuous_extend.continuousOn
      (fun t _ => hDU (frontier_subset_closure (finiteBoundary_extend_mem_frontier hb j t)))
  have hv := jordanLoop_piece_deriv_continuous (γ j) i
  have hab := (jordanLoop_piece_lt (γ j) i).le
  exact ⟨(hcomp.mul hv).intervalIntegrable_of_Icc hab,
    (hcomp.mul (Complex.continuous_conj.comp_continuousOn hv)).intervalIntegrable_of_Icc hab⟩

/-- The orientation assumption identifies the sum of the literal winding
integrals with the domain indicator outside a planar null set. -/
theorem finiteBoundary_winding_ae_indicator {D : Set ℂ} (hD : IsOpen D) {m : ℕ}
    {γ : Fin m → PiecewiseC1JordanLoop} (hb : IsPositiveFiniteJordanBoundary D γ) :
    (fun w => ∑ j : Fin m, jordanLoopWindingIndex (γ j) w) =ᵐ[volume]
      D.indicator (fun _ => (1 : ℂ)) := by
  have hnull : volume (frontier D) = 0 := by
    rw [hb.1]
    exact measure_iUnion_null fun j => volume_jordanLoop_trace (γ j)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with w hw
  by_cases hwD : w ∈ D
  · rw [indicator_of_mem hwD]
    exact hb.2.1 w hwD
  · rw [indicator_of_notMem hwD]
    apply hb.2.2 w
    intro hwc
    exact hw ⟨hwc, by simpa only [hD.interior_eq] using hwD⟩

end LowDimensionalTopology.Geometry.Quasiconformal
