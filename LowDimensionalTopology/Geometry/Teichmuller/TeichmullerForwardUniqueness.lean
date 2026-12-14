module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerTrianglePoints

/-! Forward equality triangles have a unique point at each first-endpoint distance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X]

/-- A forward equality point is fixed by its distance from the first endpoint. -/
theorem teichmuller_forward_point_unique {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    (p q x y : TeichSpace X) (hpq : p ≠ q)
    (hd : QCBookMetric.bookDistance p x = QCBookMetric.bookDistance p y)
    (hx : QCBookMetric.bookDistance p x + QCBookMetric.bookDistance x q = QCBookMetric.bookDistance p q ∨
      QCBookMetric.bookDistance p q + QCBookMetric.bookDistance q x = QCBookMetric.bookDistance p x)
    (hy : QCBookMetric.bookDistance p y + QCBookMetric.bookDistance y q = QCBookMetric.bookDistance p q ∨
      QCBookMetric.bookDistance p q + QCBookMetric.bookDistance q y = QCBookMetric.bookDistance p y) : x = y := by
  obtain ⟨m, rfl⟩ := Quot.exists_rep p
  obtain ⟨n, rfl⟩ := Quot.exists_rep q
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  obtain ⟨F⟩ := PositiveMarkedTeichmullerMap.exists_of_ne hg hX m n hpq
  have ha : F.line (QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ a)) =
      (Quot.mk _ a : TeichSpace X) := by
    rcases hx with hx | hx
    · exact F.line_eq_of_between hg hX a hx
    · exact F.line_eq_of_beyond hg hX a hx
  have hb : F.line (QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ b)) =
      (Quot.mk _ b : TeichSpace X) := by
    rcases hy with hy | hy
    · exact F.line_eq_of_between hg hX b hy
    · exact F.line_eq_of_beyond hg hX b hy
  exact ha.symm.trans ((congrArg F.line hd).trans hb)

end LowDimensionalTopology.Geometry.Teichmuller
