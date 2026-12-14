module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter05.MatrixCentralizer
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum

public section
noncomputable section

open Set Filter
open scoped MatrixGroups Polynomial

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

abbrev PencilMatrix (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {F : Type*} [Field F]

@[expose] def affineMatrixPencil (X Y : PencilMatrix F) (u : F) : PencilMatrix F := u • X + Y

@[expose] noncomputable def pencilGenerator (X Y : PencilMatrix F) (s : F) : PencilMatrix F :=
  (affineMatrixPencil X Y s)⁻¹ * X

@[expose] def polynomialMatrixAt (P : PencilMatrix F[X]) (u : F) : PencilMatrix F :=
  (Polynomial.evalRingHom u).mapMatrix P

@[expose] def affinePencilPolynomial (X Y : PencilMatrix F) : PencilMatrix F[X] :=
  Matrix.of fun i j ↦ Polynomial.X * Polynomial.C (X i j) + Polynomial.C (Y i j)

@[simp] theorem polynomialMatrixAt_affinePencilPolynomial (X Y : PencilMatrix F) (u : F) :
    polynomialMatrixAt (affinePencilPolynomial X Y) u = affineMatrixPencil X Y u := by
  ext i j
  change (Polynomial.X * Polynomial.C (X i j) + Polynomial.C (Y i j)).eval u =
    u * X i j + Y i j
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

@[expose] def projectiveMatrixMinors {R : Type*} [CommSemiring R] (A B : PencilMatrix R) : Prop :=
  ∀ i j k l, A i j * B k l = B i j * A k l

theorem pencilGenerator_not_scalar {X Y : PencilMatrix F} (hi : LinearIndependent F ![X, Y])
    {s : F} (hs : (affineMatrixPencil X Y s).det ≠ 0) :
    pencilGenerator X Y s ∉ range (Matrix.scalar (Fin 2)) := by
  rintro ⟨z, hz⟩
  let A := affineMatrixPencil X Y s
  have hscalar : z • (1 : PencilMatrix F) = A⁻¹ * X := by
    simpa only [pencilGenerator, A, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply] using hz
  have hval : z • A = X := calc
    z • A = A * (z • 1) := by rw [Matrix.mul_smul, mul_one]
    _ = A * (A⁻¹ * X) := by rw [hscalar]
    _ = X := Matrix.mul_nonsing_inv_cancel_left A X (isUnit_iff_ne_zero.mpr hs)
  have hrel : (z * s) • X + z • Y = (1 : F) • X + (0 : F) • Y := by
    simpa only [A, affineMatrixPencil, smul_add, smul_smul, one_smul, zero_smul, add_zero]
      using hval
  obtain ⟨hp, hq⟩ := hi.eq_of_pair hrel
  exact zero_ne_one (by simpa only [hq, zero_mul] using hp)

theorem normalized_affine_matrix_pencil (X Y : PencilMatrix F) (s u : F)
    (hs : (affineMatrixPencil X Y s).det ≠ 0) :
    (affineMatrixPencil X Y s)⁻¹ * affineMatrixPencil X Y u =
      1 + (u - s) • pencilGenerator X Y s := by
  have he : affineMatrixPencil X Y u = affineMatrixPencil X Y s + (u - s) • X := by
    unfold affineMatrixPencil
    module
  simp only [he, mul_add, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs), Matrix.mul_smul,
    pencilGenerator]

theorem pgl_eq_iff_unit_smul_matrix (g h : GL (Fin 2) F) :
    Matrix.ProjGenLinGroup.mk g = Matrix.ProjGenLinGroup.mk h ↔
      ∃ a : Fˣ, (a : F) • (g : PencilMatrix F) = (h : PencilMatrix F) := by
  rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  refine exists_congr fun a ↦ ?_
  rw [Units.ext_iff, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, mul_one]

theorem pgl_eq_of_minors (g h : GL (Fin 2) F)
    (hp : projectiveMatrixMinors (g : PencilMatrix F) (h : PencilMatrix F)) :
    Matrix.ProjGenLinGroup.mk g = Matrix.ProjGenLinGroup.mk h := by
  classical
  have hentry : ∃ i j : Fin 2, g i j ≠ 0 := by
    by_contra! hzero
    have he : (g : PencilMatrix F) = 0 := Matrix.ext hzero
    exact g.det_ne_zero (by rw [he, Matrix.det_zero])
  obtain ⟨i, j, hij⟩ := hentry
  let a := h i j / g i j
  have he : a • (g : PencilMatrix F) = (h : PencilMatrix F) := by
    ext k l
    change h i j / g i j * g k l = h k l
    rw [div_mul_eq_mul_div, div_eq_iff hij]
    simpa only [mul_comm] using (hp i j k l).symm
  have ha : a ≠ 0 := by
    intro hz
    have hzero : (h : PencilMatrix F) = 0 := by simpa only [hz, zero_smul] using he.symm
    exact h.det_ne_zero (by rw [hzero, Matrix.det_zero])
  exact (pgl_eq_iff_unit_smul_matrix g h).mpr ⟨Units.mk0 a ha, he⟩

private theorem commute_of_rectangle {G : Type*} [Group G] {a₀ a b₀ b c₀ c d₀ d : G}
    (h₀₀ : c₀ * a₀ = d₀ * b₀) (h₁₀ : c₀ * a = d * b₀)
    (h₀₁ : c * a₀ = d₀ * b) (h₁₁ : c * a = d * b) :
    Commute (a₀⁻¹ * a) (b₀⁻¹ * b) := by
  change (a₀⁻¹ * a) * (b₀⁻¹ * b) = (b₀⁻¹ * b) * (a₀⁻¹ * a)
  apply mul_left_cancel (a := c₀ * a₀)
  calc
    _ = (c₀ * a) * (b₀⁻¹ * b) := by group
    _ = d * b := by rw [h₁₀]; group
    _ = c * a := h₁₁.symm
    _ = (c * a₀) * (a₀⁻¹ * a) := by group
    _ = (d₀ * b) * (a₀⁻¹ * a) := by rw [h₀₁]
    _ = (d₀ * b₀) * ((b₀⁻¹ * b) * (a₀⁻¹ * a)) := by group
    _ = _ := by rw [h₀₀]

private theorem strict_commute_of_projective_commute (g h : GL (Fin 2) F)
    (hp : Commute (Matrix.ProjGenLinGroup.mk g) (Matrix.ProjGenLinGroup.mk h))
    (ht : Matrix.trace ((g : PencilMatrix F) * (h : PencilMatrix F)) ≠ 0) :
    Commute (g : PencilMatrix F) (h : PencilMatrix F) := by
  obtain ⟨a, he⟩ := (pgl_eq_iff_unit_smul_matrix (g * h) (h * g)).mp (by
    simpa only [map_mul] using hp.eq)
  have hv : (a : F) * Matrix.trace ((g : PencilMatrix F) * (h : PencilMatrix F)) =
      Matrix.trace ((g : PencilMatrix F) * (h : PencilMatrix F)) := by
    simpa only [Units.val_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm (h : PencilMatrix F) (g : PencilMatrix F)] using
      congrArg Matrix.trace he
  have ha : (a : F) = 1 := mul_right_cancel₀ ht (hv.trans (one_mul _).symm)
  simpa only [commute_iff_eq, Units.val_mul, ha, one_smul] using he

theorem polynomialMatrixAt_det_eventually_ne_zero {P : PencilMatrix F[X]} (h : P.det ≠ 0) :
    ∀ᶠ u in cofinite, (polynomialMatrixAt P u).det ≠ 0 := by
  exact (Polynomial.eventually_eval_ne_zero_cofinite h).mono fun u hu ↦ by
    simpa only [polynomialMatrixAt, ← RingHom.map_det, Polynomial.coe_evalRingHom] using hu

private theorem cofinite_regular (P : PencilMatrix F[X]) {s : F}
    (hs : (polynomialMatrixAt P s).det ≠ 0) :
    ∀ᶠ u in cofinite, (polynomialMatrixAt P u).det ≠ 0 := by
  have hd : P.det ≠ 0 := by
    intro h
    exact hs (by rw [polynomialMatrixAt, ← RingHom.map_det, h, map_zero])
  exact polynomialMatrixAt_det_eventually_ne_zero hd

private theorem cofinite_linear_nonzero (s α β : F) (h : α ≠ 0) :
    ∀ᶠ x in cofinite, α + (x - s) * β ≠ 0 := by
  let p : F[X] := Polynomial.C α + (Polynomial.X - Polynomial.C s) * Polynomial.C β
  have hp : p ≠ 0 := by
    intro he
    apply h
    simpa [p] using congrArg (Polynomial.eval s) he
  exact (Polynomial.eventually_eval_ne_zero_cofinite hp).mono fun x hx ↦ by simpa [p] using hx

private theorem generators_commute_of_values {C D : PencilMatrix F} {p q : F}
    (hp : p ≠ 0) (hq : q ≠ 0) (hc : Commute (1 + p • C) (1 + q • D)) : Commute C D := by
  have he : (p * q) • (C * D) = (p * q) • (D * C) := by
    have h := hc.eq
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul] at h
    linear_combination (norm := module) h
  exact smul_right_injective (M := PencilMatrix F) (mul_ne_zero hp hq) he

theorem commute_generators_of_pencil_square [CharZero F] (X Y Z W : PencilMatrix F)
    (L R : PencilMatrix F[X]) {s t : F}
    (hA : (affineMatrixPencil X Y s).det ≠ 0) (hB : (affineMatrixPencil Z W t).det ≠ 0)
    (hL : (polynomialMatrixAt L t).det ≠ 0) (hR : (polynomialMatrixAt R s).det ≠ 0)
    (hsquare : ∀ u v : F, projectiveMatrixMinors
      (polynomialMatrixAt L v * affineMatrixPencil X Y u)
      (polynomialMatrixAt R u * affineMatrixPencil Z W v)) :
    Commute (pencilGenerator X Y s) (pencilGenerator Z W t) := by
  let C := pencilGenerator X Y s
  let D := pencilGenerator Z W t
  let N (u : F) : PencilMatrix F := 1 + (u - s) • C
  let T (v : F) : PencilMatrix F := 1 + (v - t) • D
  have hreg (U V : PencilMatrix F) (x : F) (hx : (affineMatrixPencil U V x).det ≠ 0) :
      ∀ᶠ y in cofinite, (affineMatrixPencil U V y).det ≠ 0 := by
    simpa only [polynomialMatrixAt_affinePencilPolynomial] using
      cofinite_regular (affinePencilPolynomial U V) (s := x) (by simpa using hx)
  have trN : ∀ᶠ u in cofinite, (N u).trace ≠ 0 := by
    simpa only [N, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] using
      cofinite_linear_nonzero s (1 : PencilMatrix F).trace C.trace (by norm_num [Matrix.trace_one])
  obtain ⟨u, hus, huA, huR, huN⟩ :=
    ((eventually_cofinite_ne s).and ((hreg X Y s hA).and ((cofinite_regular R hR).and trN))).exists
  have trNT : ∀ᶠ v in cofinite, (N u * T v).trace ≠ 0 := by
    simpa only [T, mul_add, mul_one, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul] using cofinite_linear_nonzero t (N u).trace (N u * D).trace huN
  obtain ⟨v, hvt, hvB, hvL, hvT⟩ :=
    ((eventually_cofinite_ne t).and ((hreg Z W t hB).and ((cofinite_regular L hL).and trNT))).exists
  let A (x : F) (hx : (affineMatrixPencil X Y x).det ≠ 0) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero _ hx
  let B (y : F) (hy : (affineMatrixPencil Z W y).det ≠ 0) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero _ hy
  let G (x : F) (hx : (polynomialMatrixAt R x).det ≠ 0) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero _ hx
  let J (y : F) (hy : (polynomialMatrixAt L y).det ≠ 0) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero _ hy
  let π := Matrix.ProjGenLinGroup.mk (n := Fin 2) (R := F)
  have square (x y : F) (hx : (affineMatrixPencil X Y x).det ≠ 0)
      (hy : (affineMatrixPencil Z W y).det ≠ 0) (hr : (polynomialMatrixAt R x).det ≠ 0)
      (hl : (polynomialMatrixAt L y).det ≠ 0) :
      π (J y hl) * π (A x hx) = π (G x hr) * π (B y hy) := by
    rw [← map_mul, ← map_mul]
    exact pgl_eq_of_minors _ _ (hsquare x y)
  have hp := commute_of_rectangle (square s t hA hB hR hL) (square u t huA hB huR hL)
    (square s v hA hvB hR hvL) (square u v huA hvB huR hvL)
  let g := (A s hA)⁻¹ * A u huA
  let h := (B t hB)⁻¹ * B v hvB
  have hg : (g : PencilMatrix F) = N u := by
    change (↑((A s hA)⁻¹) : PencilMatrix F) * affineMatrixPencil X Y u = N u
    rw [Matrix.coe_units_inv]
    exact normalized_affine_matrix_pencil X Y s u hA
  have hh : (h : PencilMatrix F) = T v := by
    change (↑((B t hB)⁻¹) : PencilMatrix F) * affineMatrixPencil Z W v = T v
    rw [Matrix.coe_units_inv]
    exact normalized_affine_matrix_pencil Z W t v hB
  have hproj : Commute (π g) (π h) := by simpa only [g, h, map_mul, map_inv] using hp
  have hc := strict_commute_of_projective_commute g h hproj (by simpa only [hg, hh] using hvT)
  apply generators_commute_of_values (sub_ne_zero.mpr hus) (sub_ne_zero.mpr hvt)
  simpa only [hg, hh] using hc

end LowDimensionalTopology.Geometry.GeodesicRigidity
