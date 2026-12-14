/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.HyperbolicProjectiveEigenframe
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Genuine determinant-one analytic parameter frames

The positive raw eigenframe is normalized by the positive square root of
its determinant.  The result is an actual `SL₂(ℝ)` family with analytic
entry germs, and it diagonalizes the same original raw matrices.  A single
constant projective sign is allowed for the original trace.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- The discriminant of a raw projective representative retains the
square of its nonzero scalar. -/
theorem rawHyperbolicDiscriminant_smul
    (q : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    rawHyperbolicDiscriminant (q • A) = q ^ 2 * rawHyperbolicDiscriminant A := by
  simp only [rawHyperbolicDiscriminant, Matrix.trace_smul, Matrix.det_smul,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- Every nonzero raw representative of an actual hyperbolic SL matrix
has the positive determinant and positive discriminant needed by the
local analytic frame construction. -/
theorem rawHyperbolic_smul_SL_spec
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) (q : ℝ) (hq : q ≠ 0)
    (ht : 4 < (Matrix.trace S.val) ^ 2) :
    0 < (q • S.val).det ∧ 0 < rawHyperbolicDiscriminant (q • S.val) := by
  constructor
  · simpa only [Matrix.det_smul, Fintype.card_fin, Matrix.SpecialLinearGroup.det_coe,
      mul_one] using sq_pos_of_ne_zero hq
  · rw [rawHyperbolicDiscriminant_smul]
    apply mul_pos (sq_pos_of_ne_zero hq)
    simpa only [rawHyperbolicDiscriminant, Matrix.SpecialLinearGroup.det_coe, mul_one] using
      sub_pos.mpr ht

/-- Positive normalization of the actual frame, using its positive
determinant rather than an assumed special-linear eigenbasis. -/
def positiveRawParameterFrame
    (V : Matrix (Fin 2) (Fin 2) ℝ) (hV : 0 < V.det) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨(Real.sqrt V.det)⁻¹ • V, by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hV.le,
      inv_mul_cancel₀ hV.ne']⟩

/-- Scalar frame normalization retains the exact original eigenvalue
identity, with the expanding eigenvector still in the first column. -/
theorem positiveRawParameterFrame_diagonalizes
    (A V : Matrix (Fin 2) (Fin 2) ℝ) (hV : 0 < V.det) (p m : ℝ)
    (hdiag : A * V = V * !![p, 0; 0, m]) :
    (positiveRawParameterFrame V hV)⁻¹.val * A * (positiveRawParameterFrame V hV).val =
      !![p, 0; 0, m] := by
  have hframe : A * (positiveRawParameterFrame V hV).val =
      (positiveRawParameterFrame V hV).val * !![p, 0; 0, m] := by
    change A * ((Real.sqrt V.det)⁻¹ • V) =
      ((Real.sqrt V.det)⁻¹ • V) * !![p, 0; 0, m]
    rw [Matrix.mul_smul, Matrix.smul_mul, hdiag]
  simpa only [Matrix.SpecialLinearGroup.coe_inv,
    Matrix.SpecialLinearGroup.det_coe, one_smul] using
      rawHyperbolic_adjugate_conjugation A (positiveRawParameterFrame V hV).val p m hframe

/-- A raw matrix family admits genuine local analytic determinant-one
frames as soon as its actual determinant is positive at the parameter. -/
theorem exists_local_analytic_positive_parameter_frame {n : ℕ}
    {V : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {v : Fin n → ℝ}
    (hV : ∀ i j, AnalyticAt ℝ (fun x => V x i j) v) (hpos : 0 < (V v).det) :
    ∃ E : (Fin n → ℝ) → Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ i j, AnalyticAt ℝ (fun x => E x i j) v) ∧
      ∀ᶠ x in 𝓝 v, ∃ hx : 0 < (V x).det, E x = positiveRawParameterFrame (V x) hx := by
  classical
  let E : (Fin n → ℝ) → Matrix.SpecialLinearGroup (Fin 2) ℝ := fun x =>
    if h : 0 < (V x).det then positiveRawParameterFrame (V x) h else 1
  have hdet : AnalyticAt ℝ (fun x => (V x).det) v := by
    simpa only [Matrix.det_fin_two, Pi.sub_def, Pi.mul_def] using
      ((hV 0 0).mul (hV 1 1)).sub ((hV 0 1).mul (hV 1 0))
  have hnear : ∀ᶠ x in 𝓝 v, 0 < (V x).det :=
    hdet.continuousAt.eventually (Ioi_mem_nhds hpos)
  have hsqrt : AnalyticAt ℝ (fun x => Real.sqrt (V x).det) v :=
    (hdet.contDiffAt.sqrt hpos.ne').analyticAt
  refine ⟨E, ?_, ?_⟩
  · intro i j
    have hentry : AnalyticAt ℝ (fun x => (Real.sqrt (V x).det)⁻¹ * V x i j) v :=
      (hsqrt.inv (Real.sqrt_pos.mpr hpos).ne').mul (hV i j)
    apply hentry.congr
    filter_upwards [hnear] with x hx
    dsimp only [E]
    rw [dite_eq_left hx]
    rfl
  · filter_upwards [hnear] with x hx
    exact ⟨hx, dite_eq_left hx⟩

/-- The actual local positive projective eigenframe can be taken in
`SL₂(ℝ)`, while all its entries remain real analytic.  Both eigenvalue
branches are those of the SAME raw representative with one constant sign. -/
theorem rawHyperbolic_exists_local_analytic_SL_parameter_frame {n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {v : Fin n → ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) v)
    (hdet : 0 < (A v).det) (hdisc : 0 < rawHyperbolicDiscriminant (A v)) :
    ∃ (ε : ℝ) (E : (Fin n → ℝ) → Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (ε = 1 ∨ ε = -1) ∧
      (∀ i j, AnalyticAt ℝ (fun x => E x i j) v) ∧
      ∀ᶠ x in 𝓝 v, 0 < rawHyperbolicEigenMinus (ε • A x) ∧
        rawHyperbolicEigenMinus (ε • A x) < rawHyperbolicEigenPlus (ε • A x) ∧
        (E x)⁻¹.val * (ε • A x) * (E x).val =
          !![rawHyperbolicEigenPlus (ε • A x), 0; 0, rawHyperbolicEigenMinus (ε • A x)] := by
  obtain ⟨ε, V, hε, hV, hnear⟩ :=
    rawHyperbolic_exists_local_analytic_projective_eigenframe hA hdet hdisc
  obtain ⟨E, hE, hEn⟩ := exists_local_analytic_positive_parameter_frame hV hnear.self_of_nhds.1
  refine ⟨ε, E, hε, hE, ?_⟩
  filter_upwards [hnear, hEn] with x hx hEx
  obtain ⟨hVx, hEx⟩ := hEx
  rw [hEx]
  exact ⟨hx.2.1, hx.2.2.1,
    positiveRawParameterFrame_diagonalizes _ _ hVx _ _ hx.2.2.2⟩

/-- Entrywise analytic actual special-linear frames give entrywise
analytic inverses.  This is the dimension-two adjugate identity. -/
theorem analyticAt_SL_parameter_frame_inverse_entries {n : ℕ}
    {E : (Fin n → ℝ) → Matrix.SpecialLinearGroup (Fin 2) ℝ} {v : Fin n → ℝ}
    (hE : ∀ i j, AnalyticAt ℝ (fun x => E x i j) v) :
    ∀ i j, AnalyticAt ℝ (fun x => (E x)⁻¹ i j) v := by
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using hE 1 1
  · change AnalyticAt ℝ (fun x => Matrix.adjugate (E x).val 0 1) v
    simp only [Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (hE 0 1).neg
  · change AnalyticAt ℝ (fun x => Matrix.adjugate (E x).val 1 0) v
    simp only [Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (hE 1 0).neg
  · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using hE 0 0

/-- Analytic scalar matrix entries remain analytic under the actual
constructed special-linear parameter change. -/
theorem analyticAt_SL_parameter_conjugation_entries {n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {E : (Fin n → ℝ) → Matrix.SpecialLinearGroup (Fin 2) ℝ} {v : Fin n → ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) v)
    (hE : ∀ i j, AnalyticAt ℝ (fun x => E x i j) v) :
    ∀ i j, AnalyticAt ℝ
      (fun x => ((E x)⁻¹.val * A x * (E x).val) i j) v := by
  have hi := analyticAt_SL_parameter_frame_inverse_entries hE
  have hm (i j : Fin 2) : AnalyticAt ℝ
      (fun x => ((E x)⁻¹.val * A x) i j) v := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hi i 0).mul (hA 0 j)).add ((hi i 1).mul (hA 1 j))
  intro i j
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Pi.mul_def, Pi.add_def] using
    ((hm i 0).mul (hE 0 j)).add ((hm i 1).mul (hE 1 j))

end LowDimensionalTopology.Geometry.Teichmuller
