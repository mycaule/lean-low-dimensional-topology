module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Linarith

@[expose] public section
/-!
# The pointwise Kähler space form obstruction

This file formalizes the linear algebra in Lemma
the constant-sectional-curvature obstruction for Kähler metrics.
A constant sectional curvature tensor commuting with an orthogonal complex
structure vanishes in real dimension greater than two.
-/

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity

open Module Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- An orthogonal complex structure takes every vector to an orthogonal
vector. -/
theorem inner_complexStructure_self_eq_zero
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J (J x) = -x) (x : E) :
    ⟪x, J x⟫ = 0 := by
  have h := J.inner_map_map x (J x)
  rw [hJ, inner_neg_right, real_inner_comm (J x) x] at h
  rw [real_inner_comm]
  linarith

/-- In real dimension greater than two there is a nonzero vector
orthogonal to both `x` and `J x`. No orthogonal-vector existence hypothesis
is required. -/
theorem exists_nonzero_orthogonal_complexSpan [FiniteDimensional ℝ E]
    (hdim : 2 < finrank ℝ E) (J : E → E) (x : E) :
    ∃ y : E, y ≠ 0 ∧ ⟪x, y⟫ = 0 ∧ ⟪J x, y⟫ = 0 := by
  classical
  let K : Submodule ℝ E := span ℝ ({x, J x} : Set E)
  have hK : finrank ℝ K ≤ 2 := by
    calc
      finrank ℝ K ≤ ({x, J x} : Set E).ncard :=
        finrank_span_le_ncard _ (Set.toFinite _)
      _ ≤ ({J x} : Set E).ncard + 1 := Set.ncard_insert_le _ _
      _ = 2 := by simp
  have hsum := K.finrank_add_finrank_orthogonal
  have hperp : 0 < finrank ℝ Kᗮ := by omega
  obtain ⟨y, hy⟩ := (Module.finrank_pos_iff_exists_ne_zero.mp hperp)
  have hyE : (y : E) ≠ 0 := by
    intro heq
    apply hy
    exact Subtype.ext heq
  refine ⟨y, hyE, ?_, ?_⟩
  · exact K.inner_right_of_mem_orthogonal
      (subset_span (by simp)) y.property
  · exact K.inner_right_of_mem_orthogonal
      (subset_span (by simp)) y.property

/-- A real space form of dimension greater than two whose curvature
commutes with an orthogonal complex structure is flat. This is the exact
tangent-space obstruction used in the Kähler flat branch of the paper. -/
theorem constantCurvature_eq_zero_of_complexStructure
    [FiniteDimensional ℝ E] (hdim : 2 < finrank ℝ E)
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J (J x) = -x)
    (R : E → E → E →ₗ[ℝ] E) (κ : ℝ)
    (hspace : ∀ x y z,
      R x y z = κ • (⟪y, z⟫ • x - ⟪x, z⟫ • y))
    (hcomm : ∀ x y z, R x y (J z) = J (R x y z)) :
    κ = 0 := by
  have hpositive : 0 < finrank ℝ E := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpositive
  obtain ⟨y, hy, hxy, hJxy⟩ :=
    exists_nonzero_orthogonal_complexSpan hdim J x
  have hxJx : ⟪x, J x⟫ = 0 := inner_complexStructure_self_eq_zero J hJ x
  have hyJx : ⟪y, J x⟫ = 0 := by rw [real_inner_comm]; exact hJxy
  have hyx : ⟪y, x⟫ = 0 := by rw [real_inner_comm]; exact hxy
  have hzero : R x y (J x) = 0 := by simp [hspace, hyJx, hxJx]
  have hR : R x y x = 0 := by
    apply J.injective
    rw [← hcomm, hzero, map_zero]
  rw [hspace, hyx, zero_smul, zero_sub, smul_neg, neg_eq_zero, smul_smul] at hR
  have hscalar : κ * ⟪x, x⟫ = 0 := (smul_eq_zero.mp hR).resolve_right hy
  exact (mul_eq_zero.mp hscalar).resolve_right (ne_of_gt (real_inner_self_pos.mpr hx))

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity
