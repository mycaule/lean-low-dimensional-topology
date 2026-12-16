module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.KahlerContraction
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.KahlerSpaceForm
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section
/-!
# Pointwise Kähler integrability and its contraction

This file proves the linear-algebraic part of the Mikeš input: invariance
under `(x,y) ↦ (J x,J y)` of the four-term integrability tensor of a
symmetric endomorphism forces that endomorphism to be scalar in real
dimension greater than two. The contraction is derived from an actual
orthonormal basis sum; it is not an additional hypothesis.
-/

noncomputable section

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.KahlerIntegrability

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The four-term tensor appearing in the Sinyukov integrability equation. -/
def integrabilityTensor (H : E →ₗ[ℝ] E) (x y z : E) : E :=
  ⟪y, z⟫ • H x + ⟪H x, z⟫ • y - ⟪x, z⟫ • H y - ⟪H y, z⟫ • x

section Basis

variable {ι : Type*} [Fintype ι]

/-- Orthonormal expansion followed by an arbitrary linear map. -/
theorem sum_inner_smul_image (b : OrthonormalBasis ι ℝ E)
    (A : E →ₗ[ℝ] E) (v : E) :
    ∑ i, ⟪v, b i⟫ • A (b i) = A v := by
  simpa only [map_sum, map_smul, real_inner_comm] using congrArg A (b.sum_repr' v)

/-- Contracting the first and third slots gives `tr(H) y - n H y`. -/
theorem sum_integrabilityTensor (b : OrthonormalBasis ι ℝ E)
    (H : E →ₗ[ℝ] E) (y : E) :
    ∑ i, integrabilityTensor H (b i) y (b i) =
      LinearMap.trace ℝ E H • y - (Fintype.card ι : ℝ) • H y := by
  have htrace : (∑ i, ⟪H (b i), b i⟫) = LinearMap.trace ℝ E H := by
    simpa only [real_inner_comm] using (H.trace_eq_sum_inner b).symm
  have hid := sum_inner_smul_image b (LinearMap.id : E →ₗ[ℝ] E) (H y)
  simp only [LinearMap.id_apply] at hid
  simp only [integrabilityTensor, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_inner_smul_image b H y, ← Finset.sum_smul, htrace, hid]
  simp only [b.inner_eq_one, one_smul, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- The corresponding contraction after applying `J` in the first two
slots. The diagonal condition holds in an eigenbasis of symmetric `H`. -/
theorem sum_twisted_integrabilityTensor (b : OrthonormalBasis ι ℝ E)
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J (J x) = -x)
    (H : E →ₗ[ℝ] E)
    (hdiag : ∀ i, ⟪H (J (b i)), b i⟫ = 0) (y : E) :
    ∑ i, integrabilityTensor H (J (b i)) (J y) (b i) =
      -(H y) - J (H (J y)) := by
  have hfirst := sum_inner_smul_image b (H.comp J.toLinearMap) (J y)
  change (∑ i, ⟪J y, b i⟫ • H (J (b i))) = H (J (J y)) at hfirst
  rw [hJ, map_neg] at hfirst
  have hlast := sum_inner_smul_image b J.toLinearMap (H (J y))
  change (∑ i, ⟪H (J y), b i⟫ • J (b i)) = J (H (J y)) at hlast
  have horth (i : ι) : ⟪J (b i), b i⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_complexStructure_self_eq_zero J hJ (b i)
  simp only [integrabilityTensor, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hdiag, horth, zero_smul, Finset.sum_const_zero]
  rw [hfirst, hlast]
  module

end Basis

/-- The Kähler-invariant integrability tensor of a symmetric endomorphism
forces the actual contracted endomorphism equation. -/
theorem contraction_of_integrability [FiniteDimensional ℝ E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J (J x) = -x)
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric)
    (hinv : ∀ x y z,
      integrabilityTensor H (J x) (J y) z = integrabilityTensor H x y z) :
    ((finrank ℝ E : ℝ) - 1) • H -
        J.toLinearMap.comp (H.comp J.toLinearMap) =
      LinearMap.trace ℝ E H • LinearMap.id := by
  classical
  let n := finrank ℝ E
  let b := hH.eigenvectorBasis (n := n) rfl
  have hb (i : Fin n) : H (b i) = hH.eigenvalues (n := n) rfl i • b i :=
    hH.apply_eigenvectorBasis rfl i
  have hdiag (i : Fin n) : ⟪H (J (b i)), b i⟫ = 0 := by
    rw [hH (J (b i)) (b i), hb, real_inner_smul_right, real_inner_comm (b i)]
    rw [inner_complexStructure_self_eq_zero J hJ, mul_zero]
  have hsum (y : E) :
      LinearMap.trace ℝ E H • y - (n : ℝ) • H y = -(H y) - J (H (J y)) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun (i : Fin n) _ =>
      (hinv (b i) y (b i)).symm
    rw [sum_integrabilityTensor, sum_twisted_integrabilityTensor b J hJ H hdiag] at h
    simpa only [Fintype.card_fin] using h
  ext y
  change ((n : ℝ) - 1) • H y - J (H (J y)) = LinearMap.trace ℝ E H • y
  calc
    ((n : ℝ) - 1) • H y - J (H (J y)) =
        LinearMap.trace ℝ E H • y -
          (LinearMap.trace ℝ E H • y - (n : ℝ) • H y) +
          (-(H y) - J (H (J y))) := by module
    _ = LinearMap.trace ℝ E H • y := by rw [hsum]; module

/-- The full pointwise scalar conclusion, with the scalar recovered from
the trace. Only real dimension two is exceptional in the elimination. -/
theorem scalar_of_integrability [FiniteDimensional ℝ E]
    (hdim : 2 < finrank ℝ E)
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J (J x) = -x)
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric)
    (hinv : ∀ x y z,
      integrabilityTensor H (J x) (J y) z = integrabilityTensor H x y z) :
    H = (LinearMap.trace ℝ E H / (finrank ℝ E : ℝ)) • LinearMap.id := by
  apply KahlerContraction.scalar_of_kahler_contraction J.toLinearMap H
    (finrank ℝ E : ℝ) (LinearMap.trace ℝ E H)
  · ext x
    exact hJ x
  · exact_mod_cast hdim
  · exact contraction_of_integrability J hJ H hH hinv

/-- Existential form of the pointwise Mikeš conclusion. -/
theorem exists_scalar_of_integrability [FiniteDimensional ℝ E]
    (hdim : 2 < finrank ℝ E)
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J (J x) = -x)
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric)
    (hinv : ∀ x y z,
      integrabilityTensor H (J x) (J y) z = integrabilityTensor H x y z) :
    ∃ μ : ℝ, H = μ • LinearMap.id :=
  ⟨_, scalar_of_integrability hdim J hJ H hH hinv⟩

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.KahlerIntegrability
