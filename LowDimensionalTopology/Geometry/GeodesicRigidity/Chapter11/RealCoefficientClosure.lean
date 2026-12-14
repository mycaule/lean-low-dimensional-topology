module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.CommonPencilBase
public import Mathlib.Algebra.Order.Field.Subfield
public import Mathlib.FieldTheory.IsRealClosed.Real

public section
noncomputable section

open Set Polynomial
open scoped Polynomial

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

theorem real_coefficient_closure_countable (F : Subfield ℝ) [Countable F] :
    Countable (algebraicClosure F ℝ) := by
  have he : (algebraicClosure F ℝ : Set ℝ) = {x : ℝ | IsAlgebraic F x} :=
    Set.ext fun _ ↦ mem_algebraicClosure_iff
  have hs : (algebraicClosure F ℝ : Set ℝ).Countable := by rw [he]; exact Algebraic.countable F ℝ
  exact hs.to_subtype

theorem real_coefficient_closure_isRealClosed (F : Subfield ℝ) :
    IsRealClosed (algebraicClosure F ℝ) := by
  let A := algebraicClosure F ℝ
  let : IsStrictOrderedRing A := inferInstanceAs (IsStrictOrderedRing A.toSubfield)
  apply IsRealClosed.of_linearOrderedField
  · intro a ha
    let s := Real.sqrt (a : ℝ)
    have hs : s ^ 2 = (a : ℝ) := Real.sq_sqrt ha
    have hm : s ∈ A := mem_algebraicClosure_iff'.mpr (IsIntegral.of_pow (n := 2) (by decide)
      (by rw [hs]; exact mem_algebraicClosure_iff'.mp a.property))
    refine ⟨⟨s, hm⟩, Subtype.ext ?_⟩
    change (a : ℝ) = s * s
    simpa only [sq] using hs.symm
  · intro p hp
    let f := algebraMap A ℝ
    have hodd : Odd (p.map f).natDegree := by rwa [natDegree_map_eq_of_injective f.injective]
    obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hodd
    have hp₀ : p ≠ 0 := by rintro rfl; simp at hp
    have halg : IsAlgebraic A x := ⟨p, hp₀, by
      simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def, f] using hx⟩
    have hm : x ∈ A := mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic_iff F A).mpr halg)
    let y : A := ⟨x, hm⟩
    refine ⟨y, f.injective ?_⟩
    change f (p.eval y) = f 0
    rw [map_zero, ← Polynomial.eval_map_apply (p := p) f y]
    exact hx

theorem realizesPencil_extend_real_coefficients (F : Subfield ℝ) {X Y : PencilMatrix F}
    {a b c : ℝ} (h : realizesPencil X Y a b c) :
    let f := algebraMap F (algebraicClosure F ℝ)
    realizesPencil (f.mapMatrix X) (f.mapMatrix Y) a b c := by
  let A := algebraicClosure F ℝ
  let f := algebraMap F A
  have he : realPencilValue (f.mapMatrix X) (f.mapMatrix Y) a = realPencilValue X Y a := by
    ext i j
    change a * algebraMap A ℝ (algebraMap F A (X i j)) + algebraMap A ℝ (algebraMap F A (Y i j)) =
      a * algebraMap F ℝ (X i j) + algebraMap F ℝ (Y i j)
    simp only [← IsScalarTower.algebraMap_apply F A ℝ]
  change realizesPencil (f.mapMatrix X) (f.mapMatrix Y) a b c
  unfold realizesPencil
  rw [he]
  exact h

end LowDimensionalTopology.Geometry.GeodesicRigidity
