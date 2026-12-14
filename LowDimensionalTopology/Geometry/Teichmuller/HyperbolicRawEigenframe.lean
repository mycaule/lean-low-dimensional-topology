/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

/-- The actual quadratic discriminant of a raw two-by-two matrix. -/
def rawHyperbolicDiscriminant (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (Matrix.trace A) ^ 2 - 4 * A.det

def rawHyperbolicEigenPlus (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (Matrix.trace A + Real.sqrt (rawHyperbolicDiscriminant A)) / 2

def rawHyperbolicEigenMinus (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (Matrix.trace A - Real.sqrt (rawHyperbolicDiscriminant A)) / 2

/-- Positive trace and determinant select two genuine ordered positive roots,
with the exact trace and determinant of the original raw matrix. -/
theorem rawHyperbolicEigenvalues_spec (A : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : 0 < Matrix.trace A) (hdet : 0 < A.det)
    (hdisc : 0 < rawHyperbolicDiscriminant A) :
    0 < rawHyperbolicEigenMinus A ∧
      rawHyperbolicEigenMinus A < rawHyperbolicEigenPlus A ∧
      rawHyperbolicEigenPlus A + rawHyperbolicEigenMinus A = Matrix.trace A ∧
      rawHyperbolicEigenPlus A * rawHyperbolicEigenMinus A = A.det := by
  have hs := Real.sq_sqrt hdisc.le
  have hsp := Real.sqrt_pos.mpr hdisc
  have hD : rawHyperbolicDiscriminant A = (Matrix.trace A) ^ 2 - 4 * A.det := rfl
  have hslt : Real.sqrt (rawHyperbolicDiscriminant A) < Matrix.trace A := by
    nlinarith only [hs, hsp, hD, htr, hdet]
  dsimp only [rawHyperbolicEigenPlus, rawHyperbolicEigenMinus]
  refine ⟨by linarith, by linarith, by ring, ?_⟩
  nlinarith only [hs, hD]

private theorem raw_trace_det_analyticAt {n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {v : Fin n → ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) v) :
    AnalyticAt ℝ (fun x => Matrix.trace (A x)) v ∧
      AnalyticAt ℝ (fun x => (A x).det) v := by
  constructor
  · simpa only [Matrix.trace_fin_two, Pi.add_def] using (hA 0 0).add (hA 1 1)
  · simpa only [Matrix.det_fin_two, Pi.sub_def, Pi.mul_def] using
      ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

/-- Both actual quadratic roots vary analytically as local scalar germs.
No analytic choice of eigenvectors is an input. -/
theorem rawHyperbolicEigenvalues_analyticAt {n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {v : Fin n → ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) v)
    (hdisc : 0 < rawHyperbolicDiscriminant (A v)) :
    AnalyticAt ℝ (fun x => rawHyperbolicEigenPlus (A x)) v ∧
      AnalyticAt ℝ (fun x => rawHyperbolicEigenMinus (A x)) v := by
  obtain ⟨ht, hd⟩ := raw_trace_det_analyticAt hA
  have hD : AnalyticAt ℝ (fun x => rawHyperbolicDiscriminant (A x)) v :=
    (ht.pow 2).sub (analyticAt_const.mul hd)
  have hs : AnalyticAt ℝ (fun x => Real.sqrt (rawHyperbolicDiscriminant (A x))) v :=
    (hD.contDiffAt.sqrt hdisc.ne').analyticAt
  exact ⟨(ht.add hs).div_const, (ht.sub hs).div_const⟩

/-- The unnormalized spectral projector is a genuine eigenmatrix. This
identity is the explicit two-dimensional characteristic polynomial. -/
theorem rawHyperbolic_projector_identity
    (A : Matrix (Fin 2) (Fin 2) ℝ) (p m : ℝ)
    (hsum : p + m = Matrix.trace A) (hprod : p * m = A.det) :
    A * (A - m • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      p • (A - m • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have ht : p + m = A 0 0 + A 1 1 := by simpa only [Matrix.trace_fin_two] using hsum
  have hd : p * m = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    simpa only [Matrix.det_fin_two, Pi.sub_def, Pi.mul_def] using hprod
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · have h := congrArg (fun x : ℝ => A 0 0 * x) ht
    nlinarith only [h, hd]
  · have h := congrArg (fun x : ℝ => A 0 1 * x) ht
    nlinarith only [h]
  · have h := congrArg (fun x : ℝ => A 1 0 * x) ht
    nlinarith only [h]
  · have h := congrArg (fun x : ℝ => A 1 1 * x) ht
    nlinarith only [h, hd]

/-- Apply the two actual spectral projectors to one fixed reference frame.
The second column sign keeps its orientation at the reference matrix. -/
def rawHyperbolicEigenframe (A : Matrix (Fin 2) (Fin 2) ℝ) (p m : ℝ)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if j = 0 then ((A - m • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Q) i 0
    else -((A - p • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Q) i 1

/-- The explicitly constructed frame satisfies the genuine diagonalization
identity at every matrix having these trace and determinant roots. -/
theorem rawHyperbolicEigenframe_diagonalizes
    (A Q : Matrix (Fin 2) (Fin 2) ℝ) (p m : ℝ)
    (hsum : p + m = Matrix.trace A) (hprod : p * m = A.det) :
    A * rawHyperbolicEigenframe A p m Q =
      rawHyperbolicEigenframe A p m Q * !![p, 0; 0, m] := by
  have hp : A * ((A - m • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Q) =
      p • ((A - m • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Q) := by
    rw [← Matrix.mul_assoc, rawHyperbolic_projector_identity A p m hsum hprod, Matrix.smul_mul]
  have hm : A * ((A - p • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Q) =
      m • ((A - p • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Q) := by
    rw [← Matrix.mul_assoc, rawHyperbolic_projector_identity A m p
      (by simpa only [add_comm] using hsum) (by simpa only [mul_comm] using hprod), Matrix.smul_mul]
  ext i j
  fin_cases j
  · have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B i 0) hp
    norm_num [rawHyperbolicEigenframe, Matrix.mul_apply, Fin.sum_univ_two] at h ⊢
    nlinarith only [h]
  · have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B i 1) hm
    norm_num [rawHyperbolicEigenframe, Matrix.mul_apply, Fin.sum_univ_two] at h ⊢
    nlinarith only [h]

/-- At a true reference eigenframe the explicit formula is its positive
common gap scaling, rather than a newly assumed eigenvector choice. -/
theorem rawHyperbolicEigenframe_at_reference
    (A Q : Matrix (Fin 2) (Fin 2) ℝ) (p m : ℝ)
    (hQ : A * Q = Q * !![p, 0; 0, m]) :
    rawHyperbolicEigenframe A p m Q = (p - m) • Q := by
  ext i j
  fin_cases j
  · have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B i 0) hQ
    fin_cases i <;>
      norm_num [rawHyperbolicEigenframe, Matrix.mul_apply, Fin.sum_univ_two] at h ⊢ <;>
      nlinarith only [h]
  · have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B i 1) hQ
    fin_cases i <;>
      norm_num [rawHyperbolicEigenframe, Matrix.mul_apply, Fin.sum_univ_two] at h ⊢ <;>
      nlinarith only [h]

private theorem analyticAt_projector_mul_fixed_entry {n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {r : (Fin n → ℝ) → ℝ}
    {v : Fin n → ℝ} (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) v)
    (hr : AnalyticAt ℝ r v) (Q : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    AnalyticAt ℝ (fun x => ((A x - r x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Q) i j) v := by
  have h₀ := ((hA i 0).sub (hr.mul (analyticAt_const (v := (1 : Matrix (Fin 2) (Fin 2) ℝ) i 0)))).mul
    (analyticAt_const (v := Q 0 j))
  have h₁ := ((hA i 1).sub (hr.mul (analyticAt_const (v := (1 : Matrix (Fin 2) (Fin 2) ℝ) i 1)))).mul
    (analyticAt_const (v := Q 1 j))
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Pi.add_def, Pi.sub_def, Pi.mul_def] using h₀.add h₁

/-- Entries of the explicit frame are genuine analytic germs whenever
the actual matrix entries and the two actual roots are analytic. -/
theorem rawHyperbolicEigenframe_analyticAt {n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {p m : (Fin n → ℝ) → ℝ} {v : Fin n → ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) v)
    (hp : AnalyticAt ℝ p v) (hm : AnalyticAt ℝ m v)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ i j, AnalyticAt ℝ (fun x => rawHyperbolicEigenframe (A x) (p x) (m x) Q i j) v := by
  intro i j
  by_cases hj : j = 0
  · simpa only [rawHyperbolicEigenframe, hj, ite_true] using
      analyticAt_projector_mul_fixed_entry hA hm Q i 0
  · simpa only [rawHyperbolicEigenframe, hj, ite_false, Pi.neg_def] using
      (analyticAt_projector_mul_fixed_entry hA hp Q i 1).neg

/-- Every real two-by-two matrix with two distinct real characteristic
roots has a positively oriented genuine eigenbasis. The basis is explicitly
constructed from coordinate spectral projectors, not supplied as a certificate. -/
theorem rawHyperbolic_exists_positive_eigenbasis
    (A : Matrix (Fin 2) (Fin 2) ℝ) (p m : ℝ) (hgap : m < p)
    (hsum : p + m = Matrix.trace A) (hprod : p * m = A.det) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, 0 < Q.det ∧ A * Q = Q * !![p, 0; 0, m] := by
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · have ht : p + m = A 0 0 + A 1 1 := by simpa only [Matrix.trace_fin_two] using hsum
      have hd : p * m = A 0 0 * A 1 1 := by simpa only [Matrix.det_fin_two, hb, zero_mul, sub_zero] using hprod
      have hp : (p - A 0 0) * (p - A 1 1) = 0 := by
        have h := congrArg (fun x : ℝ => p * x) ht
        nlinarith only [h, hd]
      rcases mul_eq_zero.mp hp with hp | hp
      · have hp' : p = A 0 0 := sub_eq_zero.mp hp
        have hm : m = A 1 1 := by linarith only [ht, hp']
        refine ⟨1, by norm_num, ?_⟩
        rw [Matrix.mul_one, Matrix.one_mul]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hp', hm, hb, hc]
      · have hp' : p = A 1 1 := sub_eq_zero.mp hp
        have hm : m = A 0 0 := by linarith only [ht, hp']
        refine ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two], ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply, Fin.sum_univ_two, hp', hm, hb, hc]
    · let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(A 1 0); 0, 0]
      let Q := rawHyperbolicEigenframe A p m S
      have hd : Q.det = (A 1 0) ^ 2 * (p - m) := by
        dsimp only [Q, S, rawHyperbolicEigenframe]
        norm_num [rawHyperbolicEigenframe, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      refine ⟨Q, ?_, rawHyperbolicEigenframe_diagonalizes A S p m hsum hprod⟩
      rw [hd]
      exact mul_pos (sq_pos_of_ne_zero hc) (sub_pos.mpr hgap)
  · let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, A 0 1]
    let Q := rawHyperbolicEigenframe A p m S
    have hd : Q.det = (A 0 1) ^ 2 * (p - m) := by
      dsimp only [Q, S, rawHyperbolicEigenframe]
      norm_num [rawHyperbolicEigenframe, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    refine ⟨Q, ?_, rawHyperbolicEigenframe_diagonalizes A S p m hsum hprod⟩
    rw [hd]
    exact mul_pos (sq_pos_of_ne_zero hb) (sub_pos.mpr hgap)

/-- The actual adjugate coordinate change gives the exact diagonal raw
matrix, including its determinant scalar. -/
theorem rawHyperbolic_adjugate_conjugation
    (A Q : Matrix (Fin 2) (Fin 2) ℝ) (p m : ℝ)
    (hQ : A * Q = Q * !![p, 0; 0, m]) :
    Matrix.adjugate Q * A * Q = Q.det • !![p, 0; 0, m] := by
  rw [Matrix.mul_assoc, hQ, ← Matrix.mul_assoc, Matrix.adjugate_mul,
    Matrix.smul_mul, Matrix.one_mul]

/-- A local positive analytic eigenframe is actually constructed from the
entry germs at a single hyperbolic matrix. No analytic eigenvector or frame
choice is assumed, and all nearby diagonal identities are exact. -/
theorem rawHyperbolic_exists_local_analytic_eigenframe {n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {v : Fin n → ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) v)
    (htr : 0 < Matrix.trace (A v)) (hdet : 0 < (A v).det)
    (hdisc : 0 < rawHyperbolicDiscriminant (A v)) :
    ∃ V : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, AnalyticAt ℝ (fun x => V x i j) v) ∧
      ∀ᶠ x in 𝓝 v, 0 < (V x).det ∧
        0 < rawHyperbolicEigenMinus (A x) ∧
        rawHyperbolicEigenMinus (A x) < rawHyperbolicEigenPlus (A x) ∧
        A x * V x = V x * !![rawHyperbolicEigenPlus (A x), 0; 0, rawHyperbolicEigenMinus (A x)] := by
  obtain ⟨hm, hgap, hsum, hprod⟩ := rawHyperbolicEigenvalues_spec (A v) htr hdet hdisc
  obtain ⟨Q, hQpos, hQ⟩ := rawHyperbolic_exists_positive_eigenbasis (A v)
    (rawHyperbolicEigenPlus (A v)) (rawHyperbolicEigenMinus (A v)) hgap hsum hprod
  let V : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
    rawHyperbolicEigenframe (A x) (rawHyperbolicEigenPlus (A x)) (rawHyperbolicEigenMinus (A x)) Q
  obtain ⟨hp, hm'⟩ := rawHyperbolicEigenvalues_analyticAt hA hdisc
  have hV : ∀ i j, AnalyticAt ℝ (fun x => V x i j) v :=
    rawHyperbolicEigenframe_analyticAt hA hp hm' Q
  have hVv : V v = (rawHyperbolicEigenPlus (A v) - rawHyperbolicEigenMinus (A v)) • Q :=
    rawHyperbolicEigenframe_at_reference _ _ _ _ hQ
  have hVpos : 0 < (V v).det := by
    rw [hVv, Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (pow_pos (sub_pos.mpr hgap) 2) hQpos
  obtain ⟨htA, hdA⟩ := raw_trace_det_analyticAt hA
  have hDA : AnalyticAt ℝ (fun x => rawHyperbolicDiscriminant (A x)) v :=
    (htA.pow 2).sub (analyticAt_const.mul hdA)
  have hdV : AnalyticAt ℝ (fun x => (V x).det) v := (raw_trace_det_analyticAt hV).2
  have htrN : ∀ᶠ x in 𝓝 v, 0 < Matrix.trace (A x) :=
    htA.continuousAt.eventually (Ioi_mem_nhds htr)
  have hdetN : ∀ᶠ x in 𝓝 v, 0 < (A x).det :=
    hdA.continuousAt.eventually (Ioi_mem_nhds hdet)
  have hdiscN : ∀ᶠ x in 𝓝 v, 0 < rawHyperbolicDiscriminant (A x) :=
    hDA.continuousAt.eventually (Ioi_mem_nhds hdisc)
  have hVN : ∀ᶠ x in 𝓝 v, 0 < (V x).det :=
    hdV.continuousAt.eventually (Ioi_mem_nhds hVpos)
  refine ⟨V, hV, ?_⟩
  filter_upwards [htrN, hdetN, hdiscN, hVN] with x htx hdx hDx hVx
  obtain ⟨hmx, hgapx, hsumx, hprodx⟩ := rawHyperbolicEigenvalues_spec (A x) htx hdx hDx
  exact ⟨hVx, hmx, hgapx, rawHyperbolicEigenframe_diagonalizes _ _ _ _ hsumx hprodx⟩

end LowDimensionalTopology.Geometry.Teichmuller
