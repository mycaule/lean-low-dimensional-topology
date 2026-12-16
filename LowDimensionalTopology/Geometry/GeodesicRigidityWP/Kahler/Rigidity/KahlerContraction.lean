module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

@[expose] public section
/-!
# Algebraic elimination after a Kähler contraction

This file proves only the algebraic consequence of the explicit contracted
identity `(n - 1) • H - J ∘ H ∘ J = t • Id`, where `J² = -Id`.
It does not derive this identity from Sinyukov's equation or from curvature.
Those differential-geometric and contraction steps remain separate work.

The endomorphism result follows from elimination for a linear involution
whose action on the distinguished vector `e` is negation.
-/

noncomputable section

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.KahlerContraction

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Eliminate a linear involution from `a • v - C v = t • e` when `C e = -e`.
The exceptional coefficient is `a = 1`. -/
theorem involution_elimination
    (C : M →ₗ[ℝ] M) (e v : M) (a t : ℝ)
    (hC : Function.Involutive C) (he : C e = -e)
    (ha : a ≠ 1) (h : a • v - C v = t • e) :
    (a + 1) • v = t • e := by
  have hconj : a • C v - v = -(t • e) := by
    have h' := congrArg C h
    simpa only [map_sub, map_smul, hC v, he, smul_neg] using h'
  have hzero : (a - 1) • ((a + 1) • v - t • e) = 0 := by
    calc
      (a - 1) • ((a + 1) • v - t • e) =
          a • (a • v - C v - t • e) +
            (a • C v - v + t • e) := by module
      _ = 0 := by rw [h, hconj]; module
  apply sub_eq_zero.mp
  have hscaled := congrArg (fun w : M => (a - 1)⁻¹ • w) hzero
  simpa only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ha), one_smul, smul_zero]
    using hscaled

/-- Scalar solution of the contracted involution equation.
No geometric construction of the input equation is asserted. -/
theorem scalar_of_involution_contraction
    (C : M →ₗ[ℝ] M) (e v : M) (n t : ℝ)
    (hC : Function.Involutive C) (he : C e = -e)
    (hn : 2 < n) (h : (n - 1) • v - C v = t • e) :
    v = (t / n) • e := by
  have hn0 : n ≠ 0 := by linarith
  have ha : n - 1 ≠ 1 := by linarith
  have hnv : n • v = t • e := by
    simpa only [sub_add_cancel] using
      involution_elimination C e v (n - 1) t hC he ha h
  have hscaled := congrArg (fun w : M => n⁻¹ • w) hnv
  simpa only [smul_smul, inv_mul_cancel₀ hn0, one_smul,
    div_eq_mul_inv, mul_comm] using hscaled

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The linear operator on endomorphisms given by `H ↦ J ∘ H ∘ J`.
The plus sign is intentional: `J⁻¹ = -J` when `J² = -Id`. -/
def complexConjugation (J : E →ₗ[ℝ] E) :
    (E →ₗ[ℝ] E) →ₗ[ℝ] (E →ₗ[ℝ] E) where
  toFun H := J.comp (H.comp J)
  map_add' H K := by ext x; simp
  map_smul' r H := by ext x; simp

/-- `J² = -Id` implies that `H ↦ J ∘ H ∘ J` is an involution. -/
theorem complexConjugation_involutive
    (J : E →ₗ[ℝ] E) (hJ : J.comp J = -LinearMap.id) :
    Function.Involutive (complexConjugation J) := by
  have hJx (x : E) : J (J x) = -x := by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.id_apply] using LinearMap.congr_fun hJ x
  intro H
  ext x
  change J (J (H (J (J x)))) = H x
  simp only [hJx, map_neg, neg_neg]

/-- The distinguished endomorphism `Id` is negated by this involution. -/
theorem complexConjugation_id
    (J : E →ₗ[ℝ] E) (hJ : J.comp J = -LinearMap.id) :
    complexConjugation J LinearMap.id = -LinearMap.id := by
  ext x
  change J (J x) = -x
  simpa only [LinearMap.comp_apply, LinearMap.neg_apply,
    LinearMap.id_apply] using LinearMap.congr_fun hJ x

/-- The algebraic conclusion of a Kähler contraction identity.

The contraction identity itself is an explicit hypothesis, not a proved
consequence of the manuscript's manifold hypotheses in this file. Neither
self-adjointness nor finite dimensionality is needed for this elimination.
-/
theorem scalar_of_kahler_contraction
    (J H : E →ₗ[ℝ] E) (n t : ℝ)
    (hJ : J.comp J = -LinearMap.id)
    (hn : 2 < n)
    (hcontract : (n - 1) • H - J.comp (H.comp J) = t • LinearMap.id) :
    H = (t / n) • LinearMap.id := by
  exact scalar_of_involution_contraction
    (complexConjugation J) LinearMap.id H n t
    (complexConjugation_involutive J hJ)
    (complexConjugation_id J hJ) hn hcontract

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.KahlerContraction
