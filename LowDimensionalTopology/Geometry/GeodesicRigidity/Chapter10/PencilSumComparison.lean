module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.SeparatedPencilProduct

public section
noncomputable section

open scoped MatrixGroups OnePoint Polynomial

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F : Type*} [Field F] [Algebra F ℝ]

private theorem generic_projectivity_eq {ι : Type*} (x : ι → ℝ) (w : ℝ)
    (hi : AlgebraicIndependent F (fun o : Option ι ↦ o.elim w x))
    (A B : PencilMatrix (MvPolynomial ι F))
    (ha : ((MvPolynomial.aeval x).toRingHom.mapMatrix A).det ≠ 0)
    (hb : ((MvPolynomial.aeval x).toRingHom.mapMatrix B).det ≠ 0)
    (hw : projectivizeMatrix _ ha • (w : OnePoint ℝ) =
      projectivizeMatrix _ hb • (w : OnePoint ℝ)) :
    projectivizeMatrix _ ha = projectivizeMatrix _ hb := by
  have hag : genuineMatrixAgreementAt x w A B :=
    ⟨ha, hb, by simpa only [projectivizeMatrix, OnePoint.pglMk_smul] using hw⟩
  obtain ⟨a, hh⟩ := unit_smul_of_generic_matrix_agreement x w hi A B hag
  exact pgl_eq_of_minors _ _ (specialize_scalar_matrix_identity
    (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)))
    (IsFractionRing.injective _ _) hh (MvPolynomial.aeval x).toRingHom)

theorem pencil_sum_comparison (Xa Ya Xl Yl Xj Yj Xc Yc : PencilMatrix F)
    {u v w p z r : ℝ} (hi : AlgebraicIndependent F (fun o : Option (Fin 2) ↦ o.elim w ![u, v]))
    (hA : realizesPencil Xa Ya u w p) (hL : realizesPencil Xl Yl v p r)
    (hJ : realizesPencil Xj Yj u v z) (hC : realizesPencil Xc Yc z w r)
    (hdA : (realPencilValue Xa Ya u).det ≠ 0) (hdL : (realPencilValue Xl Yl v).det ≠ 0)
    (hdC : (realPencilValue Xc Yc z).det ≠ 0) :
    realPencilProjectivity Xl Yl v hdL * realPencilProjectivity Xa Ya u hdA =
      realPencilProjectivity Xc Yc z hdC := by
  let x := ![u, v]
  let e := (MvPolynomial.aeval x : PencilSquareRing F →ₐ[F] ℝ).toRingHom
  let AP (i : Fin 2) (X Y : PencilMatrix F) := pencilInVariable i (affinePencilPolynomial X Y)
  have hev (i : Fin 2) (X Y : PencilMatrix F) :
      e.mapMatrix (AP i X Y) = realPencilValue X Y (x i) :=
    (aeval_pencilInVariable x i _).trans (eval₂_affine_pencil X Y (x i))
  let J := AP 0 Xj Yj
  let n := J 0 0 * MvPolynomial.X 1 + J 0 1
  let d := J 1 0 * MvPolynomial.X 1 + J 1 1
  let Y (P : PencilMatrix F) : PencilMatrix (PencilSquareRing F) := MvPolynomial.C.mapMatrix P
  let B := n • Y Xc + d • Y Yc
  let A := AP 1 Xl Yl * AP 0 Xa Ya
  let j := realPencilValue Xj Yj u
  have hje (i k : Fin 2) : e (J i k) = j i k :=
    congrArg (fun M : PencilMatrix ℝ ↦ M i k) (hev 0 Xj Yj)
  have hx : e (MvPolynomial.X 1) = v := MvPolynomial.aeval_X x 1
  have hen : e n = j 0 0 * v + j 0 1 := by simp only [n, map_add, map_mul, hx, hje]
  have hed : e d = j 1 0 * v + j 1 1 := by simp only [d, map_add, map_mul, hx, hje]
  obtain ⟨hdj, hj⟩ := hJ
  have hact : (if j 1 0 * v + j 1 1 = 0 then (∞ : OnePoint ℝ)
      else ↑((j 0 0 * v + j 0 1) / (j 1 0 * v + j 1 1))) = ↑z :=
    (OnePoint.smul_some_eq_ite (g := .mkOfDetNeZero _ hdj) (k := v)).symm.trans hj
  have hd : e d ≠ 0 := by
    intro hz
    rw [hed] at hz
    exact OnePoint.infty_ne_coe z (by simpa only [ite_eq_left hz] using hact)
  have hdj' : j 1 0 * v + j 1 1 ≠ 0 := by rwa [← hed]
  have hn : e n = z * e d := by
    rw [hen, hed]
    exact (div_eq_iff hdj').mp (OnePoint.coe_injective (by simpa only [ite_eq_right hdj'] using hact))
  have hB : e.mapMatrix B = e d • realPencilValue Xc Yc z := by
    have heC (t : F) : e (MvPolynomial.C t) = algebraMap F ℝ t := MvPolynomial.aeval_C x t
    ext i k
    change e (n * MvPolynomial.C (Xc i k) + d * MvPolynomial.C (Yc i k)) =
      e d * (z * algebraMap F ℝ (Xc i k) + algebraMap F ℝ (Yc i k))
    rw [e.map_add, e.map_mul, e.map_mul, hn, heC, heC]
    ring
  have hA' : e.mapMatrix A = realPencilValue Xl Yl v * realPencilValue Xa Ya u := by
    rw [map_mul, hev, hev]
    rfl
  have hda : (e.mapMatrix A).det ≠ 0 := by
    rw [hA', Matrix.det_mul]
    exact mul_ne_zero hdL hdA
  have hdb : (e.mapMatrix B).det ≠ 0 := by
    rw [hB, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hd) hdC
  have haP : projectivizeMatrix _ hda =
      realPencilProjectivity Xl Yl v hdL * realPencilProjectivity Xa Ya u hdA := by
    apply congrArg Matrix.ProjGenLinGroup.mk
    exact Units.ext hA'
  have hbP : realPencilProjectivity Xc Yc z hdC = projectivizeMatrix _ hdb :=
    (pgl_eq_iff_unit_smul_matrix _ _).mpr ⟨Units.mk0 _ hd, hB.symm⟩
  apply haP.symm.trans
  apply Eq.trans _ hbP.symm
  apply generic_projectivity_eq x w hi A B hda hdb
  rw [haP, ← hbP, mul_smul]
  obtain ⟨_, hAw⟩ := hA
  obtain ⟨_, hLw⟩ := hL
  obtain ⟨_, hCw⟩ := hC
  simp only [realPencilProjectivity, OnePoint.pglMk_smul, hAw, hLw, hCw]

end LowDimensionalTopology.Geometry.GeodesicRigidity
