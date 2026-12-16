module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Similarity
public import Mathlib.RingTheory.Coprime.Basic

/-!
# The shortest edge among the nodes of a punctured torus

Use the primitive slope representatives for the Farey vertices. The geometric
input about the lengths of Farey edges is kept separately in Unproved.
-/

@[expose] public section
noncomputable section

open UniformSpace

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

/-- Primitive slopes with a fixed choice of sign, including infinity. -/
structure Slope where
  num : ℤ
  den : ℤ
  primitive : IsCoprime num den
  sign : 0 < den ∨ den = 0 ∧ num = 1

/-- Farey adjacency is intersection number one. -/
def Slope.adjacent (a b : Slope) : Prop := |a.num * b.den - b.num * a.den| = 1

/-- The distance information in Brock–Margalit, Sections 3.1 and 3.2. -/
structure FareyLengths (T : Type*) [MetricSpace T] where
  atSlope : Slope ≃ {p : Completion T // Missing p}
  length : ℝ
  edge : ∀ a b, a.adjacent b → dist (atSlope a).val (atSlope b).val = length
  apart : ∀ a b, a ≠ b → ¬ a.adjacent b → length < dist (atSlope a).val (atSlope b).val

/-- Existence and attainment of a negative scale observable. The sign comes
from distinct boundary points, and no numerical value of the length is needed. -/
theorem FareyLengths.exists_score {T : Type*} [MetricSpace T] (L : FareyLengths T) :
    ∃ s, BoundaryScore T s := by
  let a : Slope := ⟨1, 0, isCoprime_one_left, Or.inr ⟨rfl, rfl⟩⟩
  let b : Slope := ⟨0, 1, isCoprime_one_right, Or.inl one_pos⟩
  have hab : a ≠ b := fun h => one_ne_zero (α := ℤ) (congrArg Slope.num h)
  have hedge : a.adjacent b := by simp [Slope.adjacent, a, b]
  refine ⟨_, _, _, (L.atSlope a).property, (L.atSlope b).property,
    fun h => hab (L.atSlope.injective (Subtype.ext h)), rfl, ?_⟩
  intro x y hx hy hxy
  obtain ⟨u, hu⟩ := L.atSlope.surjective ⟨x, hx⟩
  obtain ⟨v, hv⟩ := L.atSlope.surjective ⟨y, hy⟩
  have huv : u ≠ v := by
    rintro rfl
    exact hxy (congrArg Subtype.val (hu.symm.trans hv))
  have hu' : (L.atSlope u).val = x := congrArg Subtype.val hu
  have hv' : (L.atSlope v).val = y := congrArg Subtype.val hv
  rw [L.edge _ _ hedge, ← hu', ← hv']
  by_cases h : u.adjacent v
  · exact (L.edge u v h).ge
  · exact (L.apart u v huv h).le

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
