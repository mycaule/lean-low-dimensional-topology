module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section
/-!
# The pointwise spectral step in projective rigidity

This file proves the linear-algebraic part of
the pointwise parallel-comparison argument.  At a point, a symmetric
endomorphism commuting with the curvature endomorphisms is scalar when every
orthogonal two-plane has strictly negative curvature numerator.

The family `R` is linear in its third argument. No curvature symmetry or
manifold identity is assumed or needed for this particular step. Establishing
that a parallel comparison endomorphism commutes with the actual curvature,
and proving that the resulting scalar is globally constant, are separate
geometric obligations; this file does not assert either of them.
-/

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity

open LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The curvature numerator between two eigenvectors with distinct
eigenvalues vanishes whenever the endomorphism commutes with curvature.
This is the algebraic identity used in the paper's final spectral argument. -/
theorem curvature_inner_eq_zero_of_distinct_eigenvalues
    (B : E →ₗ[ℝ] E) (hB : B.IsSymmetric)
    (R : E → E → E →ₗ[ℝ] E)
    (hcomm : ∀ x y z, B (R x y z) = R x y (B z))
    {x y : E} {α β : ℝ} (hx : B x = α • x) (hy : B y = β • y)
    (hαβ : α ≠ β) : inner ℝ (R x y y) x = 0 := by
  have hR : B (R x y y) = β • R x y y := by
    rw [hcomm, hy, map_smul]
  have hmul : β * inner ℝ (R x y y) x = α * inner ℝ (R x y y) x := by
    calc
      β * inner ℝ (R x y y) x = inner ℝ (B (R x y y)) x := by
        rw [hR, real_inner_smul_left]
      _ = inner ℝ (R x y y) (B x) := hB _ _
      _ = α * inner ℝ (R x y y) x := by rw [hx, real_inner_smul_right]
  exact (mul_eq_mul_right_iff.mp hmul).resolve_left (Ne.symm hαβ)

/-- Pointwise rigidity of a symmetric endomorphism commuting with a family
whose sectional-curvature numerators are strictly negative. The conclusion
uses a real scalar and the actual identity linear map on `E`. -/
theorem comparison_eq_smul_id_of_negative_curvature
    [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E) (hB : B.IsSymmetric)
    (R : E → E → E →ₗ[ℝ] E)
    (hcomm : ∀ x y z, B (R x y z) = R x y (B z))
    (hneg : ∀ x y : E, x ≠ 0 → y ≠ 0 → inner ℝ x y = 0 →
      inner ℝ (R x y y) x < 0) :
    ∃ c : ℝ, B = c • LinearMap.id := by
  classical
  by_cases hE : Subsingleton E
  · let := hE
    exact ⟨0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  · let : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    let n := Module.finrank ℝ E
    let b := hB.eigenvectorBasis (n := n) rfl
    let eigenvals := hB.eigenvalues (n := n) rfl
    have hb (i : Fin n) : B (b i) = eigenvals i • b i :=
      hB.apply_eigenvectorBasis rfl i
    have heigenvals (i j : Fin n) : eigenvals i = eigenvals j := by
      by_contra hij
      have hindices : i ≠ j := by
        intro h
        exact hij (congrArg eigenvals h)
      have hzero := curvature_inner_eq_zero_of_distinct_eigenvalues B hB R hcomm
        (hb i) (hb j) hij
      exact (ne_of_lt (hneg (b i) (b j) (b.orthonormal.ne_zero i)
        (b.orthonormal.ne_zero j) (b.inner_eq_zero hindices))) hzero
    let i₀ : Fin n := ⟨0, Module.finrank_pos⟩
    refine ⟨eigenvals i₀, b.toBasis.ext fun i => ?_⟩
    change B (b i) = eigenvals i₀ • b i
    rw [hb i, heigenvals i i₀]

/-- Positive-definiteness makes the pointwise comparison scalar positive.
The zero-dimensional case is included, choosing the positive scalar `1`. -/
theorem comparison_eq_pos_smul_id_of_negative_curvature
    [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E) (hB : B.IsSymmetric)
    (hpos : ∀ x : E, x ≠ 0 → 0 < inner ℝ (B x) x)
    (R : E → E → E →ₗ[ℝ] E)
    (hcomm : ∀ x y z, B (R x y z) = R x y (B z))
    (hneg : ∀ x y : E, x ≠ 0 → y ≠ 0 → inner ℝ x y = 0 →
      inner ℝ (R x y y) x < 0) :
    ∃ c : ℝ, 0 < c ∧ B = c • LinearMap.id := by
  classical
  by_cases hE : Subsingleton E
  · let := hE
    exact ⟨1, zero_lt_one, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  · let : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    obtain ⟨c, hc⟩ := comparison_eq_smul_id_of_negative_curvature B hB R hcomm hneg
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hcx : 0 < c * inner ℝ x x := by
      simpa only [hc, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left]
        using hpos x hx
    exact ⟨c, (mul_pos_iff_of_pos_right (real_inner_self_pos.mpr hx)).mp hcx, hc⟩

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity
