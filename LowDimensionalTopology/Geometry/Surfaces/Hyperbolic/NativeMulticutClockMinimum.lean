module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutPeriodMinimum

/-! The full cyclic minimum uses one free real clock on every lifted cuff;
the repeated final cuff has the same clock as the first cuff. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane BigOperators

namespace LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
open Hyperbolic

variable {ι : Type*} {X : Type} [TopologicalSpace X] {p : ℍ → X}
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    {Z : ι → Set X} {reference : ι → Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}
    (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n)

def cyclicParameters (_d : NativeMulticutCrossingPeriodData p Γ Z reference b T n)
    (hn : 0 < n) (u : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.lastCases (u ⟨0, hn⟩) u

@[simp] theorem cyclicParameters_castSucc (hn : 0 < n) (u : Fin n → ℝ) (i : Fin n) :
    d.cyclicParameters hn u i.castSucc = u i := by simp [cyclicParameters]

@[simp] theorem cyclicParameters_last (hn : 0 < n) (u : Fin n → ℝ) :
    d.cyclicParameters hn u (Fin.last n) = u ⟨0, hn⟩ := by simp [cyclicParameters]

def cyclicClockPoints (hn : 0 < n) (u : Fin n → ℝ) : d.CyclicPoints := by
  refine ⟨fun i => d.normalizer i • imaginaryAxisParam (d.cyclicParameters hn u i),
    fun i => mem_range_self _, ?_⟩
  change d.normalizer (Fin.last n) • imaginaryAxisParam (d.cyclicParameters hn u (Fin.last n)) =
    d.deck • (d.normalizer 0 • imaginaryAxisParam (d.cyclicParameters hn u 0))
  have h0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
  rw [d.normalizer_last, cyclicParameters_last, ← h0, cyclicParameters_castSucc, mul_smul]

@[simp] theorem cyclicClockPoints_castSucc (hn : 0 < n) (u : Fin n → ℝ) (i : Fin n) :
    (d.cyclicClockPoints hn u).val i.castSucc = d.normalizer i.castSucc • imaginaryAxisParam (u i) := by
  change d.normalizer i.castSucc • imaginaryAxisParam (d.cyclicParameters hn u i.castSucc) = _
  rw [cyclicParameters_castSucc]

theorem cyclicClockPoints_surjective (hn : 0 < n) : Function.Surjective (d.cyclicClockPoints hn) := by
  intro x
  choose u hu using fun i : Fin n => x.property.1 i.castSucc
  refine ⟨u, Subtype.ext (funext fun i => ?_)⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [(d.cyclicClockPoints hn u).property.2, x.property.2]
    apply congrArg (d.deck • ·)
    have h0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
    have h := (d.cyclicClockPoints_castSucc hn u ⟨0, hn⟩).trans (hu ⟨0, hn⟩)
    simpa only [h0] using h
  · rw [cyclicClockPoints_castSucc]
    exact hu j

def periodClockCost (hn : 0 < n) (u : Fin n → ℝ) : ℝ :=
  d.periodCost (d.cyclicClockPoints hn u)

theorem periodClockCost_eq (hn : 0 < n) (u : Fin n → ℝ) :
    d.periodClockCost hn u = ∑ i : Fin n,
      dist (d.normalizer i.castSucc • imaginaryAxisParam (d.cyclicParameters hn u i.castSucc))
        (d.normalizer i.succ • imaginaryAxisParam (d.cyclicParameters hn u i.succ)) := rfl

theorem periodClockCost_ge_period (hn : 0 < n) (u : Fin n → ℝ) : T ≤ d.periodClockCost hn u :=
  d.periodCost_ge_period _

theorem periodClockCost_isLeast (hn : 0 < n) : IsLeast (range (d.periodClockCost hn)) T := by
  obtain ⟨u, hu⟩ := d.cyclicClockPoints_surjective hn d.originalCyclicPoints
  refine ⟨⟨u, ?_⟩, ?_⟩
  · change d.periodCost (d.cyclicClockPoints hn u) = T
    rw [hu, d.periodCost_originalCyclicPoints]
  · rintro _ ⟨v, rfl⟩
    exact d.periodClockCost_ge_period hn v

theorem periodClockCost_iInf (hn : 0 < n) : (⨅ u : Fin n → ℝ, d.periodClockCost hn u) = T :=
  (d.periodClockCost_isLeast hn).csInf_eq

end LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
