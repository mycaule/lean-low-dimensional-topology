module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.CollapsePencils
public import Mathlib.LinearAlgebra.CrossProduct

/-! # The alternatives for a pair of projective pencils -/

@[expose] public section
noncomputable section

open Set Matrix

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open AnalyticZeroLines Envelope Collapse

/-- Either the intersections agree with a single projectivity wherever defined,
or every line admitting infinitely many collinear images meets a fixed finite
set of at most three projective points (possibly at infinity). -/
def PencilDichotomy (N M : Column →ₗ[ℝ] Column) : Prop :=
  (∃ P : Matrix3, ∀ x y : Point,
    Proportional (N (lift x) ⨯₃ M (lift x)) (lift y) → ActsAt P x y) ∨
  ∃ E : Set Column, E.Finite ∧ E.ncard ≤ 3 ∧ (∀ z ∈ E, z ≠ 0) ∧
    ∀ L K : AffineLine,
      {x : Point | x ∈ line L ∧ ∃ y ∈ line K,
        Proportional (N (lift x) ⨯₃ M (lift x)) (lift y)}.Infinite →
      ∃ z ∈ E, incidentForm L z = 0

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
