module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.PencilSquare
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer

public section
noncomputable section

open Set Filter
open scoped Polynomial MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F : Type*} [Field F]

abbrev PencilSquareRing (F : Type*) [Field F] := MvPolynomial (Fin 2) F

@[expose] def pencilInVariable (i : Fin 2) (P : PencilMatrix F[X]) :
    PencilMatrix (PencilSquareRing F) :=
  (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)).mapMatrix P

private theorem eval_pencilInVariable (z : Fin 2 → F) (i : Fin 2) (P : PencilMatrix F[X]) :
    (MvPolynomial.eval z).mapMatrix (pencilInVariable i P) = polynomialMatrixAt P (z i) := by
  have hC : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id F := by ext x; simp
  ext a b
  change MvPolynomial.eval z ((P a b).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
    (P a b).eval (z i)
  simp only [Polynomial.hom_eval₂, hC, MvPolynomial.eval_X, Polynomial.eval₂_id]

@[expose] def RationalPencilSquare (X Y Z W : PencilMatrix F) (L R : PencilMatrix F[X]) : Prop :=
  let ι := algebraMap (PencilSquareRing F) (FractionRing (PencilSquareRing F))
  ∃ a : (FractionRing (PencilSquareRing F))ˣ,
    (a : FractionRing (PencilSquareRing F)) •
      ι.mapMatrix (pencilInVariable 1 L * pencilInVariable 0 (affinePencilPolynomial X Y)) =
      ι.mapMatrix (pencilInVariable 0 R * pencilInVariable 1 (affinePencilPolynomial Z W))

theorem specialize_scalar_matrix_identity {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {A B : PencilMatrix R} {c : K}
    (hc : c • f.mapMatrix A = f.mapMatrix B) (e : R →+* F) :
    projectiveMatrixMinors (e.mapMatrix A) (e.mapMatrix B) := by
  have he (i j : Fin 2) : c * f (A i j) = f (B i j) :=
    congrArg (fun M : PencilMatrix K ↦ M i j) hc
  intro i j k l
  have h : A i j * B k l = B i j * A k l := by
    apply hf
    rw [map_mul, map_mul, ← he i j, ← he k l, mul_assoc]
    exact mul_left_comm _ _ _
  exact (e.map_mul _ _).symm.trans ((congrArg e h).trans (e.map_mul _ _))

theorem RationalPencilSquare.specialize {X Y Z W : PencilMatrix F} {L R : PencilMatrix F[X]}
    (hsquare : RationalPencilSquare X Y Z W L R) (u v : F) :
    projectiveMatrixMinors (polynomialMatrixAt L v * affineMatrixPencil X Y u)
      (polynomialMatrixAt R u * affineMatrixPencil Z W v) := by
  obtain ⟨a, ha⟩ := hsquare
  have h := specialize_scalar_matrix_identity
    (algebraMap (PencilSquareRing F) (FractionRing (PencilSquareRing F)))
    (IsFractionRing.injective _ _) ha (MvPolynomial.eval ![u, v])
  simpa only [map_mul, eval_pencilInVariable, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, polynomialMatrixAt_affinePencilPolynomial] using h

theorem exists_regular_pencil_base [CharZero F] {K : Type*} [Field K] (f : F →+* K)
    (X Y : PencilMatrix F) (P : PencilMatrix K[X])
    (hA : (affinePencilPolynomial X Y).det ≠ 0) (hP : P.det ≠ 0) :
    ∃ s : F, (affineMatrixPencil X Y s).det ≠ 0 ∧ (polynomialMatrixAt P (f s)).det ≠ 0 := by
  have hreg := f.injective.tendsto_cofinite.eventually
    (polynomialMatrixAt_det_eventually_ne_zero hP)
  simpa only [polynomialMatrixAt_affinePencilPolynomial] using
    ((polynomialMatrixAt_det_eventually_ne_zero hA).and hreg).exists

theorem exists_polynomial_matrix_representative (g : GL (Fin 2) (FractionRing F[X])) :
    ∃ P : PencilMatrix F[X], P.det ≠ 0 ∧ ∃ a : (FractionRing F[X])ˣ,
      (algebraMap F[X] (FractionRing F[X])).mapMatrix P =
        (a : FractionRing F[X]) • (g : PencilMatrix (FractionRing F[X])) := by
  let K := FractionRing F[X]
  let f := algebraMap F[X] K
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors F[X])
    (fun i : Fin 2 × Fin 2 ↦ g i.1 i.2)
  have numer (i j : Fin 2) : ∃ p : F[X], f p = f (b : F[X]) * g i j := by
    obtain ⟨p, hp⟩ := hb (i, j)
    exact ⟨p, by simpa only [Algebra.smul_def] using hp⟩
  choose P hP using numer
  have hb0 : f (b : F[X]) ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
  let a : Kˣ := Units.mk0 _ hb0
  have he : f.mapMatrix (Matrix.of P) = (a : K) • (g : PencilMatrix K) := Matrix.ext hP
  refine ⟨Matrix.of P, ?_, a, he⟩
  intro hzero
  have hd := congrArg Matrix.det he
  rw [← RingHom.map_det, hzero, map_zero, Matrix.det_smul] at hd
  exact (mul_ne_zero (pow_ne_zero _ a.ne_zero) g.det_ne_zero) hd.symm

end LowDimensionalTopology.Geometry.GeodesicRigidity
