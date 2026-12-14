module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.PencilGroupParameters

public section
noncomputable section

open Set
open scoped MatrixGroups Polynomial

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F : Type*} [Field F] [Algebra F ℝ]

def realPolynomialMatrix (P : PencilMatrix F[X]) (v : ℝ) : PencilMatrix ℝ :=
  (Polynomial.eval₂RingHom (algebraMap F ℝ) v).mapMatrix P

private theorem realPolynomialMatrix_at_base (P : PencilMatrix F[X]) (s : F) :
    realPolynomialMatrix P (algebraMap F ℝ s) =
      (algebraMap F ℝ).mapMatrix (polynomialMatrixAt P s) := by
  ext i j
  change (P i j).eval₂ (algebraMap F ℝ) (algebraMap F ℝ s) = algebraMap F ℝ ((P i j).eval s)
  exact Polynomial.eval₂_at_apply (algebraMap F ℝ) s

theorem realPolynomialMatrix_affine (X Y : PencilMatrix F) (v : ℝ) :
    realPolynomialMatrix (affinePencilPolynomial X Y) v = realPencilValue X Y v := by
  ext i j
  change (Polynomial.X * Polynomial.C (X i j) + Polynomial.C (Y i j)).eval₂ _ v =
    v * algebraMap F ℝ (X i j) + algebraMap F ℝ (Y i j)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]

abbrev projectivizeMatrix {K : Type*} [Field K] (M : PencilMatrix K) (hd : M.det ≠ 0) :
    PGL(2, K) := Matrix.ProjGenLinGroup.mk (.mkOfDetNeZero M hd)

theorem RationalPencilSquare.real_square {X Y Z W : PencilMatrix F} {L R : PencilMatrix F[X]}
    (hsquare : RationalPencilSquare X Y Z W L R) (u v : ℝ)
    (hu : (realPencilValue X Y u).det ≠ 0) (hv : (realPencilValue Z W v).det ≠ 0)
    (hl : (realPolynomialMatrix L v).det ≠ 0) (hr : (realPolynomialMatrix R u).det ≠ 0) :
    projectivizeMatrix _ hl * realPencilProjectivity X Y u hu =
      projectivizeMatrix _ hr * realPencilProjectivity Z W v hv := by
  let z := ![u, v]
  obtain ⟨a, ha⟩ := hsquare
  have hh := specialize_scalar_matrix_identity
    (algebraMap (PencilSquareRing F) (FractionRing (PencilSquareRing F)))
    (IsFractionRing.injective _ _) ha (MvPolynomial.aeval z).toRingHom
  have he (i : Fin 2) (P : PencilMatrix F[X]) :
      (MvPolynomial.aeval z : PencilSquareRing F →ₐ[F] ℝ).toRingHom.mapMatrix
        (pencilInVariable i P) = realPolynomialMatrix P (z i) := aeval_pencilInVariable z i P
  change Matrix.ProjGenLinGroup.mk _ * Matrix.ProjGenLinGroup.mk _ =
    Matrix.ProjGenLinGroup.mk _ * Matrix.ProjGenLinGroup.mk _
  rw [← map_mul, ← map_mul]
  apply pgl_eq_of_minors _ _
  change projectiveMatrixMinors (realPolynomialMatrix L v * realPencilValue X Y u)
    (realPolynomialMatrix R u * realPencilValue Z W v)
  simpa only [map_mul, he, realPolynomialMatrix_affine, z, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] using hh

private theorem separated_product_at {G : Type*} [Group G] {C C₀ D A B B₀ P Q : G}
    (h : C * A = D * B) (h₀ : C₀ * A = D * B₀)
    (hc : Commute (P⁻¹ * A) (Q⁻¹ * B₀)) :
    C * A = (C₀ * P * (Q⁻¹ * B₀)⁻¹) * (P⁻¹ * A) * (Q⁻¹ * B) := by
  calc
    C * A = (D * B₀) * (B₀⁻¹ * B) := by rw [h]; group
    _ = (C₀ * A) * (B₀⁻¹ * B) := by rw [h₀]
    _ = (C₀ * P) * ((P⁻¹ * A) * (Q⁻¹ * B₀)⁻¹) * (Q⁻¹ * B) := by group
    _ = _ := by rw [hc.inv_right.eq]; group

theorem separated_pencil_product [CharZero F] {X Y Z W : PencilMatrix F} {L R : PencilMatrix F[X]}
    (hsquare : RationalPencilSquare X Y Z W L R) (hB : (affinePencilPolynomial Z W).det ≠ 0)
    (hL : L.det ≠ 0) (P Q : PGL(2, F)) (H : Subgroup (PGL(2, ℝ)))
    (hc : ∀ a ∈ H, ∀ b ∈ H, Commute a b)
    (ha : ∀ u (h : (realPencilValue X Y u).det ≠ 0),
      (Matrix.ProjGenLinGroup.map (algebraMap F ℝ) P)⁻¹ * realPencilProjectivity X Y u h ∈ H)
    (hb : ∀ v (h : (realPencilValue Z W v).det ≠ 0),
      (Matrix.ProjGenLinGroup.map (algebraMap F ℝ) Q)⁻¹ * realPencilProjectivity Z W v h ∈ H) :
    ∃ C : PGL(2, F), ∀ u v (hu : (realPencilValue X Y u).det ≠ 0)
      (hv : (realPencilValue Z W v).det ≠ 0) (hl : (realPolynomialMatrix L v).det ≠ 0)
      (_ : (realPolynomialMatrix R u).det ≠ 0),
      projectivizeMatrix _ hl * realPencilProjectivity X Y u hu =
        Matrix.ProjGenLinGroup.map (algebraMap F ℝ) C *
          ((Matrix.ProjGenLinGroup.map (algebraMap F ℝ) P)⁻¹ * realPencilProjectivity X Y u hu) *
          ((Matrix.ProjGenLinGroup.map (algebraMap F ℝ) Q)⁻¹ *
            realPencilProjectivity Z W v hv) := by
  let f := algebraMap F ℝ
  let j := Matrix.ProjGenLinGroup.map (n := Fin 2) f
  obtain ⟨t, ht, hLt⟩ := exists_regular_pencil_base (RingHom.id F) Z W L hB hL
  let T := projectivizeMatrix (affineMatrixPencil Z W t) ht
  let M := projectivizeMatrix (polynomialMatrixAt L t) hLt
  have base_aff : realPencilValue Z W (f t) = f.mapMatrix (affineMatrixPencil Z W t) := by
    rw [← realPolynomialMatrix_affine, realPolynomialMatrix_at_base,
      polynomialMatrixAt_affinePencilPolynomial]
  have base_L : realPolynomialMatrix L (f t) = f.mapMatrix (polynomialMatrixAt L t) :=
    realPolynomialMatrix_at_base L t
  have ht' : (realPencilValue Z W (f t)).det ≠ 0 := by
    rw [base_aff, ← RingHom.map_det]
    exact (map_ne_zero_iff f f.injective).mpr ht
  have hLt' : (realPolynomialMatrix L (f t)).det ≠ 0 := by
    rw [base_L, ← RingHom.map_det]
    exact (map_ne_zero_iff f f.injective).mpr hLt
  have hT : realPencilProjectivity Z W (f t) ht' = j T := by
    apply congrArg Matrix.ProjGenLinGroup.mk
    exact Units.ext base_aff
  have hM : projectivizeMatrix _ hLt' = j M := by
    apply congrArg Matrix.ProjGenLinGroup.mk
    exact Units.ext base_L
  refine ⟨M * P * (Q⁻¹ * T)⁻¹, fun u v hu hv hl hr ↦ ?_⟩
  have he := separated_product_at (P := j P) (Q := j Q) (hsquare.real_square u v hu hv hl hr)
    (hsquare.real_square u (f t) hu ht' hLt' hr)
    (hc _ (ha u hu) _ (hb (f t) ht'))
  simpa only [hM, hT, map_mul, map_inv, j] using he

end LowDimensionalTopology.Geometry.GeodesicRigidity
