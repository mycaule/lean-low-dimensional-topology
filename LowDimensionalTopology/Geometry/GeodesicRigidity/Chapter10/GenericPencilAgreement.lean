module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.ProjectiveLineAgreement
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.RationalPencilSquare
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

public section
noncomputable section

open scoped MatrixGroups OnePoint Polynomial

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F E : Type*} [Field F] [Field E] [DecidableEq E] [Algebra F E]

omit [DecidableEq E] in
private theorem numerator_ne_zero_at_pole (g : GL (Fin 2) E) (w : E)
    (hw : g 1 0 * w + g 1 1 = 0) : g 0 0 * w + g 0 1 ≠ 0 := by
  intro hz
  apply g.det_ne_zero
  rw [Matrix.det_fin_two]
  linear_combination g 0 0 * hw - g 1 0 * hz

private theorem smul_eq_iff_row_products (g h : GL (Fin 2) E) (w : E) :
    g • (w : OnePoint E) = h • (w : OnePoint E) ↔
      (g 0 0 * w + g 0 1) * (h 1 0 * w + h 1 1) =
        (h 0 0 * w + h 0 1) * (g 1 0 * w + g 1 1) := by
  by_cases hg : g 1 0 * w + g 1 1 = 0
  · by_cases hh : h 1 0 * w + h 1 1 = 0
    · simp [OnePoint.smul_some_eq_ite, hg, hh]
    · simp [OnePoint.smul_some_eq_ite, hg, hh, numerator_ne_zero_at_pole g w hg]
  · by_cases hh : h 1 0 * w + h 1 1 = 0
    · simp [OnePoint.smul_some_eq_ite, hg, hh, numerator_ne_zero_at_pole h w hh]
    · simpa only [OnePoint.smul_some_eq_ite, ite_eq_right hg, ite_eq_right hh,
        OnePoint.coe_eq_coe] using
        (div_eq_div_iff hg hh (a := g 0 0 * w + g 0 1) (c := h 0 0 * w + h 0 1))

@[expose] def genuineMatrixAgreementAt {ι : Type*} (x : ι → E) (w : E)
    (A B : PencilMatrix (MvPolynomial ι F)) : Prop :=
  let e := (MvPolynomial.aeval x : MvPolynomial ι F →ₐ[F] E).toRingHom
  ∃ (ha : (e.mapMatrix A).det ≠ 0) (hb : (e.mapMatrix B).det ≠ 0),
    Matrix.GeneralLinearGroup.mkOfDetNeZero _ ha • (w : OnePoint E) =
      Matrix.GeneralLinearGroup.mkOfDetNeZero _ hb • (w : OnePoint E)

theorem unit_smul_of_generic_matrix_agreement [CharZero E] {ι : Type*} (x : ι → E) (w : E)
    (hi : AlgebraicIndependent F (fun o : Option ι ↦ o.elim w x))
    (A B : PencilMatrix (MvPolynomial ι F)) (hag : genuineMatrixAgreementAt x w A B) :
    ∃ a : (FractionRing (MvPolynomial ι F))ˣ,
      (a : FractionRing (MvPolynomial ι F)) •
        (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))).mapMatrix A =
        (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))).mapMatrix B := by
  classical
  let S := MvPolynomial ι F
  let e := (MvPolynomial.aeval x : S →ₐ[F] E).toRingHom
  let q := algebraMap S (FractionRing S)
  obtain ⟨ha, hb, hw⟩ := hag
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero (e.mapMatrix A) ha
  let h := Matrix.GeneralLinearGroup.mkOfDetNeZero (e.mapMatrix B) hb
  have eg (i j : Fin 2) : g i j = e (A i j) := rfl
  have eh (i j : Fin 2) : h i j = e (B i j) := rfl
  let row (M : PencilMatrix S) (i : Fin 2) : MvPolynomial (Option ι) F :=
    MvPolynomial.rename Option.some (M i 0) * MvPolynomial.X none +
      MvPolynomial.rename Option.some (M i 1)
  have hrow (r : E) (M : PencilMatrix S) (i : Fin 2) :
      MvPolynomial.aeval (fun o : Option ι ↦ o.elim r x) (row M i) =
        e (M i 0) * r + e (M i 1) := by
    change MvPolynomial.aeval (fun o : Option ι ↦ o.elim r x) (row M i) =
      MvPolynomial.aeval x (M i 0) * r + MvPolynomial.aeval x (M i 1)
    simp only [row, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
      Function.comp_def, Option.elim_none, Option.elim_some]
  have hpol : row A 0 * row B 1 = row B 0 * row A 1 := by
    apply algebraicIndependent_iff_injective_aeval.mp hi
    simpa only [map_mul, hrow, eg, eh] using (smul_eq_iff_row_products g h w).mp hw
  have hall (r : E) : Matrix.ProjGenLinGroup.mk g • (r : OnePoint E) =
      Matrix.ProjGenLinGroup.mk h • (r : OnePoint E) := by
    simp only [OnePoint.pglMk_smul]
    apply (smul_eq_iff_row_products g h r).mpr
    simpa only [map_mul, hrow, eg, eh] using
      congrArg (MvPolynomial.aeval (fun o : Option ι ↦ o.elim r x) :
        MvPolynomial (Option ι) F →ₐ[F] E) hpol
  have hproj := pgl_eq_of_agree_on_three (OnePoint.coe_injective.ne (zero_ne_one : (0 : E) ≠ 1))
    (OnePoint.coe_injective.ne (by norm_num : (0 : E) ≠ 2))
    (OnePoint.coe_injective.ne (by norm_num : (1 : E) ≠ 2)) (hall 0) (hall 1) (hall 2)
  obtain ⟨a, hscale⟩ := (pgl_eq_iff_unit_smul_matrix g h).mp hproj
  have hentry (i j : Fin 2) : (a : E) * e (A i j) = e (B i j) :=
    congrArg (fun M : PencilMatrix E ↦ M i j) hscale
  have hinj : Function.Injective e := (hi.comp Option.some (Option.some_injective ι))
  have hq : Function.Injective q := IsFractionRing.injective _ _
  have hex : ∃ i j : Fin 2, e (A i j) ≠ 0 := by
    by_contra! hz
    have hzero : e.mapMatrix A = 0 := Matrix.ext hz
    exact ha (by rw [hzero, Matrix.det_zero])
  obtain ⟨i, j, hij⟩ := hex
  have h₁ : q (A i j) ≠ 0 := (map_ne_zero_iff q hq).mpr fun hz ↦
    hij ((congrArg e hz).trans e.map_zero)
  have h₂ : q (B i j) ≠ 0 := (map_ne_zero_iff q hq).mpr fun hz ↦
    mul_ne_zero a.ne_zero hij ((hentry i j).trans ((congrArg e hz).trans e.map_zero))
  refine ⟨Units.mk0 (q (B i j) / q (A i j)) (div_ne_zero h₂ h₁), ?_⟩
  ext k l
  change q (B i j) / q (A i j) * q (A k l) = q (B k l)
  rw [div_mul_eq_mul_div, div_eq_iff h₁, ← map_mul, ← map_mul]
  apply congrArg q
  apply hinj
  rw [map_mul, map_mul, ← hentry i j, ← hentry k l]
  exact mul_right_comm _ _ _

theorem RationalPencilSquare.of_generic_action [CharZero E] (X Y Z W : PencilMatrix F)
    (L R : PencilMatrix F[X]) (x : Fin 2 → E) (w : E)
    (hi : AlgebraicIndependent F (fun o : Option (Fin 2) ↦ o.elim w x))
    (hag : genuineMatrixAgreementAt x w
      (pencilInVariable 1 L * pencilInVariable 0 (affinePencilPolynomial X Y))
      (pencilInVariable 0 R * pencilInVariable 1 (affinePencilPolynomial Z W))) :
    RationalPencilSquare X Y Z W L R :=
  unit_smul_of_generic_matrix_agreement x w hi _ _ hag

omit [DecidableEq E] in
theorem aeval_pencilInVariable (x : Fin 2 → E) (i : Fin 2) (P : PencilMatrix F[X]) :
    (MvPolynomial.aeval x : PencilSquareRing F →ₐ[F] E).toRingHom.mapMatrix
      (pencilInVariable i P) = (Polynomial.eval₂RingHom (algebraMap F E) (x i)).mapMatrix P := by
  let e := (MvPolynomial.aeval x : PencilSquareRing F →ₐ[F] E).toRingHom
  have he : e.comp MvPolynomial.C = algebraMap F E :=
    RingHom.ext fun r ↦ MvPolynomial.aeval_C x r
  have heX : e (MvPolynomial.X i) = x i := MvPolynomial.aeval_X x i
  ext j k
  change e ((P j k).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
    (P j k).eval₂ (algebraMap F E) (x i)
  rw [Polynomial.hom_eval₂, he, heX]

theorem four_branch_actions_agree {ι : Type*} (x : ι → E) (w : E)
    (A B L R : PencilMatrix (MvPolynomial ι F)) (gA gB gL gR : GL (Fin 2) E)
    (hA : (gA : PencilMatrix E) = (MvPolynomial.aeval x).toRingHom.mapMatrix A)
    (hB : (gB : PencilMatrix E) = (MvPolynomial.aeval x).toRingHom.mapMatrix B)
    (hL : (gL : PencilMatrix E) = (MvPolynomial.aeval x).toRingHom.mapMatrix L)
    (hR : (gR : PencilMatrix E) = (MvPolynomial.aeval x).toRingHom.mapMatrix R)
    (p q r : OnePoint E) (hp : gA • (w : OnePoint E) = p) (hq : gB • (w : OnePoint E) = q)
    (hl : gL • p = r) (hr : gR • q = r) : genuineMatrixAgreementAt x w (L * A) (R * B) := by
  let e := (MvPolynomial.aeval x : MvPolynomial ι F →ₐ[F] E).toRingHom
  have h₁ : (↑(gL * gA) : PencilMatrix E) = e.mapMatrix (L * A) := by
    rw [Units.val_mul, hL, hA, map_mul]
  have h₂ : (↑(gR * gB) : PencilMatrix E) = e.mapMatrix (R * B) := by
    rw [Units.val_mul, hR, hB, map_mul]
  have hd₁ : (e.mapMatrix (L * A)).det ≠ 0 := by rw [← h₁]; exact (gL * gA).det_ne_zero
  have hd₂ : (e.mapMatrix (R * B)).det ≠ 0 := by rw [← h₂]; exact (gR * gB).det_ne_zero
  refine ⟨hd₁, hd₂, ?_⟩
  have he₁ : Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd₁ = gL * gA := Units.ext h₁.symm
  have he₂ : Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd₂ = gR * gB := Units.ext h₂.symm
  rw [he₁, he₂, mul_smul, mul_smul, hp, hq, hl, hr]

end LowDimensionalTopology.Geometry.GeodesicRigidity
