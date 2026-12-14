module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.GenericPencilAgreement
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.PencilRightGroups
public import Mathlib.Analysis.Real.Cardinality

public section
noncomputable section

open Set Filter
open scoped Polynomial MatrixGroups OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F : Type*} [Field F] [Algebra F ℝ]

@[expose] def realPencilValue (X Y : PencilMatrix F) (u : ℝ) : PencilMatrix ℝ :=
  affineMatrixPencil ((algebraMap F ℝ).mapMatrix X) ((algebraMap F ℝ).mapMatrix Y) u

@[expose] def realizesPencil (X Y : PencilMatrix F) (u w v : ℝ) : Prop :=
  ∃ hd : (realPencilValue X Y u).det ≠ 0,
    Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd • (w : OnePoint ℝ) = (v : OnePoint ℝ)

theorem eval₂_affine_pencil (X Y : PencilMatrix F) (u : ℝ) :
    (Polynomial.eval₂RingHom (algebraMap F ℝ) u).mapMatrix (affinePencilPolynomial X Y) =
      realPencilValue X Y u := by
  ext i j
  change (Polynomial.X * Polynomial.C (X i j) + Polynomial.C (Y i j)).eval₂ _ u =
    u * algebraMap F ℝ (X i j) + algebraMap F ℝ (Y i j)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]

theorem realizesPencil.det_ne_zero {X Y : PencilMatrix F} {u w v : ℝ}
    (hr : realizesPencil X Y u w v) : (affinePencilPolynomial X Y).det ≠ 0 := by
  obtain ⟨hd, _⟩ := hr
  intro h
  apply hd
  rw [← eval₂_affine_pencil, ← RingHom.map_det, h, map_zero]

noncomputable def pencilBase (X Y : PencilMatrix F) : F := by
  classical
  exact if h : ∃ s, (affineMatrixPencil X Y s).det ≠ 0 then h.choose else 0

omit [Algebra F ℝ] in
theorem pencilBase_regular [CharZero F] {X Y : PencilMatrix F}
    (hd : (affinePencilPolynomial X Y).det ≠ 0) :
    (affineMatrixPencil X Y (pencilBase X Y)).det ≠ 0 := by
  have h : ∃ s, (affineMatrixPencil X Y s).det ≠ 0 := by
    simpa only [polynomialMatrixAt_affinePencilPolynomial] using
      (polynomialMatrixAt_det_eventually_ne_zero hd).exists
  simpa only [pencilBase, dite_eq_left h] using h.choose_spec

abbrev basePencilGenerator (X Y : PencilMatrix F) := pencilGenerator X Y (pencilBase X Y)

abbrev realPencilRightGroup (X Y : PencilMatrix F) :=
  pencilRightGroup ((algebraMap F ℝ).mapMatrix (basePencilGenerator X Y))

theorem dependent_pencil_realizations_equal {X Y : PencilMatrix F}
    (hdep : ¬ LinearIndependent F ![X, Y]) {u v w p q : ℝ}
    (hp : realizesPencil X Y u w p) (hq : realizesPencil X Y v w q) : p = q := by
  let f := algebraMap F ℝ
  have hform : ∃ M : PencilMatrix ℝ, ∃ b : ℝ → ℝ, ∀ x, realPencilValue X Y x = b x • M := by
    by_cases hY : Y = 0
    · exact ⟨f.mapMatrix X, id, fun x ↦ by simp [realPencilValue, affineMatrixPencil, hY, f]⟩
    · have hex : ∃ a : F, a • Y = X := by
        by_contra! hn
        exact hdep (linearIndependent_fin2.mpr ⟨hY, hn⟩)
      obtain ⟨a, rfl⟩ := hex
      have hm : f.mapMatrix (a • Y) = f a • f.mapMatrix Y :=
        Matrix.ext fun i j ↦ f.map_mul a (Y i j)
      refine ⟨f.mapMatrix Y, fun x ↦ x * f a + 1, fun x ↦ ?_⟩
      change x • f.mapMatrix (a • Y) + f.mapMatrix Y = (x * f a + 1) • f.mapMatrix Y
      rw [hm, smul_smul, add_smul, one_smul]
  obtain ⟨M, b, hm⟩ := hform
  obtain ⟨hu, hpu⟩ := hp
  obtain ⟨hv, hqv⟩ := hq
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hu
  let k := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hv
  have hb (x : ℝ) (hx : (realPencilValue X Y x).det ≠ 0) : b x ≠ 0 := by
    intro hz
    exact hx (by rw [hm, hz, zero_smul, Matrix.det_zero])
  have he : Matrix.ProjGenLinGroup.mk g = Matrix.ProjGenLinGroup.mk k := by
    apply (pgl_eq_iff_unit_smul_matrix g k).mpr
    refine ⟨Units.mk0 (b v / b u) (div_ne_zero (hb v hv) (hb u hu)), ?_⟩
    change (b v / b u) • realPencilValue X Y u = realPencilValue X Y v
    rw [hm, hm, smul_smul, div_mul_cancel₀ _ (hb u hu)]
  have hact : g • (w : OnePoint ℝ) = k • (w : OnePoint ℝ) := by
    simpa only [OnePoint.pglMk_smul] using
      congrArg (fun P : PGL(2, ℝ) ↦ P • (w : OnePoint ℝ)) he
  exact OnePoint.coe_injective (hpu.symm.trans (hact.trans hqv))

@[expose] def affinePencilInOneVariable (X Y : PencilMatrix F) :
    PencilMatrix (MvPolynomial (Fin 1) F) :=
  Matrix.of fun i j ↦ MvPolynomial.X 0 * MvPolynomial.C (X i j) + MvPolynomial.C (Y i j)

@[expose] def SameRationalPencil (X Y Z W : PencilMatrix F) : Prop :=
  let R := MvPolynomial (Fin 1) F
  let e := algebraMap R (FractionRing R)
  ∃ a : (FractionRing R)ˣ, (a : FractionRing R) • e.mapMatrix (affinePencilInOneVariable X Y) =
    e.mapMatrix (affinePencilInOneVariable Z W)

theorem same_pencil_of_generic_realizations {X Y Z W : PencilMatrix F} {u w v : ℝ}
    (hi : AlgebraicIndependent F (fun o : Option (Fin 1) ↦ o.elim w ![u]))
    (hA : realizesPencil X Y u w v) (hB : realizesPencil Z W u w v) :
    SameRationalPencil X Y Z W := by
  let e := (MvPolynomial.aeval ![u] : MvPolynomial (Fin 1) F →ₐ[F] ℝ).toRingHom
  have hev (U V : PencilMatrix F) :
      e.mapMatrix (affinePencilInOneVariable U V) = realPencilValue U V u := by
    ext i j
    change MvPolynomial.aeval ![u] (MvPolynomial.X 0 * MvPolynomial.C (U i j) +
      MvPolynomial.C (V i j)) = u * algebraMap F ℝ (U i j) + algebraMap F ℝ (V i j)
    simp
  apply unit_smul_of_generic_matrix_agreement ![u] w hi
  obtain ⟨h₁, hw₁⟩ := hA
  obtain ⟨h₂, hw₂⟩ := hB
  change ∃ (h₁' : (e.mapMatrix _).det ≠ 0) (h₂' : (e.mapMatrix _).det ≠ 0), _
  rw [hev, hev]
  exact ⟨h₁, h₂, hw₁.trans hw₂.symm⟩

theorem rational_square_of_four_realizations (X Y Z W U V P Q : PencilMatrix F)
    {u v w p q r : ℝ} (hi : AlgebraicIndependent F (fun o : Option (Fin 2) ↦ o.elim w ![u, v]))
    (hA : realizesPencil X Y u w p) (hB : realizesPencil Z W v w q)
    (hL : realizesPencil U V v p r) (hR : realizesPencil P Q u q r) :
    RationalPencilSquare X Y Z W (affinePencilPolynomial U V) (affinePencilPolynomial P Q) := by
  let z := ![u, v]
  let e := (MvPolynomial.aeval z : PencilSquareRing F →ₐ[F] ℝ).toRingHom
  have he (i : Fin 2) (M N : PencilMatrix F) :
      e.mapMatrix (pencilInVariable i (affinePencilPolynomial M N)) = realPencilValue M N (z i) :=
    (aeval_pencilInVariable z i _).trans (eval₂_affine_pencil M N (z i))
  obtain ⟨hdA, hpA⟩ := hA
  obtain ⟨hdB, hpB⟩ := hB
  obtain ⟨hdL, hpL⟩ := hL
  obtain ⟨hdR, hpR⟩ := hR
  apply RationalPencilSquare.of_generic_action _ _ _ _ _ _ z w hi
  exact four_branch_actions_agree z w _ _ _ _
    (.mkOfDetNeZero _ hdA) (.mkOfDetNeZero _ hdB) (.mkOfDetNeZero _ hdL) (.mkOfDetNeZero _ hdR)
    (he 0 X Y).symm (he 1 Z W).symm (he 1 U V).symm (he 0 P Q).symm
    (p : OnePoint ℝ) (q : OnePoint ℝ) (r : OnePoint ℝ) hpA hpB hpL hpR

end LowDimensionalTopology.Geometry.GeodesicRigidity
