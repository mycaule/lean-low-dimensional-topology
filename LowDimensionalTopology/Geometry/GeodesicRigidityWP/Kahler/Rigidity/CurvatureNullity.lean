module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section
/-!
# Negative curvature has trivial curvature nullity

These pointwise lemmas supply the negative-curvature step used to eliminate
a parallel gradient in the proof of `thm:projective-rigidity-zh` in
the projective-rigidity argument.  A nonzero vector admits a nonzero perpendicular vector in
dimension at least two, and strict negativity contradicts its lying in the
curvature nullity.

Here `R` is a family of linear maps on an actual finite-dimensional real
inner product space. The geometric identity that a parallel vector is
annihilated by curvature must be established separately for an actual
connection; it is not claimed by this file.
-/

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A nonzero vector in dimension at least two has a nonzero perpendicular
vector. The existence follows from the dimension formula for the orthogonal
complement, rather than being an additional hypothesis. -/
theorem exists_nonzero_orthogonal_of_two_le_finrank
    (hdim : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0) :
    ∃ x : E, x ≠ 0 ∧ inner ℝ x v = 0 := by
  have hsum := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv] at hsum
  have hpos : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by
    by_contra h
    have hz := Nat.eq_zero_of_not_pos h
    rw [hz, Nat.add_zero] at hsum
    rw [← hsum] at hdim
    exact Nat.not_succ_le_self 1 hdim
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨x, ?_, Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.property⟩
  intro hx0
  exact hx (Subtype.ext hx0)

/-- Strictly negative sectional-curvature numerators rule out any nonzero
vector `v` for which all expressions `R x v v` vanish. -/
theorem eq_zero_of_curvature_diagonal_eq_zero
    (hdim : 2 ≤ Module.finrank ℝ E)
    (R : E → E → E →ₗ[ℝ] E)
    (hneg : ∀ x y : E, x ≠ 0 → y ≠ 0 → inner ℝ x y = 0 →
      inner ℝ (R x y y) x < 0)
    {v : E} (hzero : ∀ x : E, R x v v = 0) : v = 0 := by
  by_contra hv
  obtain ⟨x, hx, hxv⟩ := exists_nonzero_orthogonal_of_two_le_finrank hdim hv
  have hlt := hneg x v hx hv hxv
  rw [hzero x, inner_zero_left] at hlt
  exact (lt_irrefl 0) hlt

/-- In strictly negative curvature the common kernel of all curvature
endomorphisms is zero. This is the pointwise obstruction to a nonzero
parallel gradient used in the paper. -/
theorem eq_zero_of_curvature_nullity
    (hdim : 2 ≤ Module.finrank ℝ E)
    (R : E → E → E →ₗ[ℝ] E)
    (hneg : ∀ x y : E, x ≠ 0 → y ≠ 0 → inner ℝ x y = 0 →
      inner ℝ (R x y y) x < 0)
    {v : E} (hnull : ∀ x y : E, R x y v = 0) : v = 0 :=
  eq_zero_of_curvature_diagonal_eq_zero hdim R hneg (fun x => hnull x v)

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity
