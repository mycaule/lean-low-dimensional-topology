module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutCrossingPeriodData
public import Mathlib.Algebra.BigOperators.Fin

/-! The original geodesic period realizes the minimum of the full cyclic
distance sum on its fixed labelled sequence of complete lifted cuffs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane BigOperators

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

private theorem dist_le_fin_adjacent_sum {Y : Type*} [PseudoMetricSpace Y]
    (n : ℕ) (x : Fin (n + 1) → Y) :
    dist (x 0) (x (Fin.last n)) ≤ ∑ i : Fin n, dist (x i.castSucc) (x i.succ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let y : Fin (n + 1) → Y := fun i => x i.castSucc
    have hi := ih y
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    simp only [y, h0] at hi
    rw [Fin.sum_univ_castSucc]
    calc
      dist (x 0) (x (Fin.last (n + 1))) ≤
          dist (x 0) (x (Fin.last n).castSucc) +
            dist (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) := dist_triangle _ _ _
      _ ≤ (∑ i : Fin n, dist (y i.castSucc) (y i.succ)) +
          dist (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) := add_le_add hi le_rfl
      _ = _ := rfl

private theorem fin_sum_adjacent_sub (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (x i.succ - x i.castSucc)) = x (Fin.last n) - x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hi := ih (fun i => x i.castSucc)
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    change (∑ i : Fin n, (x i.succ.castSucc - x i.castSucc.castSucc)) +
      (x (Fin.last (n + 1)) - x (Fin.last n).castSucc) = _
    rw [hi, h0]
    ring

namespace NativeMulticutCrossingPeriodData

variable {ι : Type*} {X : Type} [TopologicalSpace X] {p : ℍ → X}
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    {Z : ι → Set X} {reference : ι → Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}
    (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n)

/-- One point on each specified lifted cuff, with the last point exactly
the original deck translate of the first point. -/
def CyclicPoints :=
  {x : Fin (n + 1) → ℍ //
    (∀ i, x i ∈ range (fun r : ℝ => d.normalizer i • imaginaryAxisParam r)) ∧
      x (Fin.last n) = d.deck • x 0}

def periodCost (x : d.CyclicPoints) : ℝ :=
  ∑ i : Fin n, dist (x.val i.castSucc) (x.val i.succ)

/-- The actual crossing points of the unchanged original geodesic. -/
def originalCyclicPoints : d.CyclicPoints := by
  refine ⟨fun i => d.clock (d.cuts i), d.crossing, ?_⟩
  change d.clock (d.cuts (Fin.last n)) = d.deck • d.clock (d.cuts 0)
  rw [d.cuts_last, d.cuts_zero]
  simpa only [zero_add] using d.equivariance 0

theorem periodCost_originalCyclicPoints : d.periodCost d.originalCyclicPoints = T := by
  have hdist (i : Fin n) :
      dist (d.clock (d.cuts i.castSucc)) (d.clock (d.cuts i.succ)) =
        d.cuts i.succ - d.cuts i.castSucc := by
    have hm : d.cuts i.castSucc < d.cuts i.succ :=
      d.cuts.strictMono (show i.castSucc < i.succ from by change i.val < i.val + 1; omega)
    rw [d.geodesic.1.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hm)]
    ring
  change (∑ i : Fin n, dist (d.clock (d.cuts i.castSucc)) (d.clock (d.cuts i.succ))) = T
  simp_rw [hdist]
  rw [fin_sum_adjacent_sub, d.cuts_last, d.cuts_zero, sub_zero]

theorem periodCost_ge_period (x : d.CyclicPoints) : T ≤ d.periodCost x := by
  have hbound := d.displacement_lower (x.val 0)
  rw [← x.property.2] at hbound
  exact hbound.trans (dist_le_fin_adjacent_sum n x.val)

theorem periodCost_isLeast : IsLeast (range d.periodCost) T := by
  refine ⟨⟨d.originalCyclicPoints, d.periodCost_originalCyclicPoints⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact d.periodCost_ge_period x

theorem periodCost_iInf : (⨅ x : d.CyclicPoints, d.periodCost x) = T :=
  d.periodCost_isLeast.csInf_eq

theorem exists_periodCost_minimizer :
    ∃ x : d.CyclicPoints, d.periodCost x = T ∧ ∀ y : d.CyclicPoints, d.periodCost x ≤ d.periodCost y :=
  ⟨d.originalCyclicPoints, d.periodCost_originalCyclicPoints,
    fun y => by rw [d.periodCost_originalCyclicPoints]; exact d.periodCost_ge_period y⟩

end NativeMulticutCrossingPeriodData
end LowDimensionalTopology.Geometry.Surfaces
