module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.PencilGroupCharts

public section
noncomputable section

open Set
open scoped MatrixGroups OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F : Type*} [Field F]

@[expose] def PencilGroupKind.representative (k : PencilGroupKind) (z : OnePoint F) :
    PencilMatrix F :=
  z.elim (k.matrix 1 0) (fun x ↦ k.matrix x 1)

@[expose] def PencilGroupKind.Valid (k : PencilGroupKind) (z : OnePoint F) : Prop :=
  (k.representative z).det ≠ 0

@[expose] def PencilGroupKind.value (k : PencilGroupKind) (z : OnePoint F) (hz : k.Valid z) :
    PGL(2, F) :=
  Matrix.ProjGenLinGroup.mk (.mkOfDetNeZero _ hz)

def PencilGroupKind.identityParameter (k : PencilGroupKind) : F :=
  match k with
  | .split => 1
  | _ => 0

theorem PencilGroupKind.identity_representative (k : PencilGroupKind) :
    k.representative (k.identityParameter (F := F) : OnePoint F) = 1 := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [PencilGroupKind.identityParameter, PencilGroupKind.representative, PencilGroupKind.matrix]

theorem PencilGroupKind.valid_identity (k : PencilGroupKind) :
    k.Valid (k.identityParameter (F := F) : OnePoint F) := by
  simp [PencilGroupKind.Valid, k.identity_representative]

theorem PencilGroupKind.value_identity (k : PencilGroupKind) :
    k.value (k.identityParameter (F := F) : OnePoint F) k.valid_identity = 1 := by
  apply congrArg Matrix.ProjGenLinGroup.mk
  apply Units.ext
  exact k.identity_representative

theorem PencilGroupKind.valid_at_infty [LinearOrder F] [IsStrictOrderedRing F]
    (k : PencilGroupKind) :
    k.Valid (∞ : OnePoint F) ↔ k = .circular := by
  change (k.matrix (1 : F) 0).det ≠ 0 ↔ _
  rw [k.matrix_det_ne_zero]
  cases k <;> simp

theorem PencilGroupKind.valid_at_finite [LinearOrder F] [IsStrictOrderedRing F]
    (k : PencilGroupKind) (x : F) : k.Valid (x : OnePoint F) ↔ k ≠ .split ∨ x ≠ 0 := by
  change (k.matrix x 1).det ≠ 0 ↔ _
  rw [k.matrix_det_ne_zero]
  cases k <;> simp

private theorem standard_matrix_smul (k : PencilGroupKind) (a q d : F) :
    a • k.matrix q d = k.matrix (a * q) (a * d) := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [PencilGroupKind.matrix]

private theorem homogeneous_normalization (k : PencilGroupKind) (q d : ℝ)
    (hd : (k.matrix q d).det ≠ 0) :
    let z : OnePoint ℝ := if d = 0 then ∞ else ↑(q / d)
    ∃ a : ℝˣ, (a : ℝ) • k.representative z = k.matrix q d := by
  by_cases h : d = 0
  · have hq : q ≠ 0 := by
      intro hq
      rw [hq, h, k.matrix_det_ne_zero] at hd
      cases k <;> simp at hd
    refine ⟨Units.mk0 q hq, ?_⟩
    simp [h, PencilGroupKind.representative, standard_matrix_smul]
  · refine ⟨Units.mk0 d h, ?_⟩
    simp [h, PencilGroupKind.representative, standard_matrix_smul, mul_div_cancel₀ _ h]

@[expose] def conjugatedPencilValue (k : PencilGroupKind) (G : GL (Fin 2) F) (z : OnePoint F)
    (hz : k.Valid z) : PGL(2, F) :=
  Matrix.ProjGenLinGroup.mk G * k.value z hz * (Matrix.ProjGenLinGroup.mk G)⁻¹

theorem PencilNormalForm.value_mem {C : PencilMatrix F} (N : PencilNormalForm C)
    (hC : C ∉ range (Matrix.scalar (Fin 2))) (z : OnePoint F) (hz : N.kind.Valid z) :
    conjugatedPencilValue N.kind N.basis z hz ∈ pencilRightGroup C := by
  let T := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hz
  let M := N.basis * T * N.basis⁻¹
  have hm : (M : PencilMatrix F) * N.basis =
      N.basis * N.kind.representative z := by
    change ((N.basis : PencilMatrix F) * T * (↑N.basis⁻¹ : PencilMatrix F)) * N.basis = _
    rw [mul_assoc _ (↑N.basis⁻¹ : PencilMatrix F), Units.inv_mul, mul_one,
      show T.val = N.kind.representative z from rfl]
  have hp : Matrix.ProjGenLinGroup.mk M = conjugatedPencilValue N.kind N.basis z hz := by
    simp only [M, conjugatedPencilValue, PencilGroupKind.value, T, map_mul, map_inv]
  apply (N.mem_right_group_iff hC _).mpr
  cases z with
  | infty => exact ⟨M, 1, 0, hm, hp⟩
  | coe x => exact ⟨M, x, 1, hm, hp⟩

theorem PencilNormalForm.real_right_group_iff {C : PencilMatrix ℝ} (N : PencilNormalForm C)
    (hC : C ∉ range (Matrix.scalar (Fin 2))) (p : PGL(2, ℝ)) :
    p ∈ pencilRightGroup C ↔ ∃ (z : OnePoint ℝ) (hz : N.kind.Valid z),
      conjugatedPencilValue N.kind N.basis z hz = p := by
  constructor
  · intro hp
    obtain ⟨g, q, d, hG, rfl⟩ := (N.mem_right_group_iff hC _).mp hp
    let M := N.basis⁻¹ * g * N.basis
    have hM : (M : PencilMatrix ℝ) = N.kind.matrix q d := by
      change (↑N.basis⁻¹ : PencilMatrix ℝ) * g * N.basis = _
      rw [mul_assoc, hG, Units.inv_mul_cancel_left]
    have hm : (N.kind.matrix q d).det ≠ 0 := by rw [← hM]; exact M.det_ne_zero
    let z : OnePoint ℝ := if d = 0 then ∞ else ↑(q / d)
    obtain ⟨a, ha⟩ := homogeneous_normalization N.kind q d hm
    have hz : N.kind.Valid z := by
      intro he
      exact hm (by rw [← ha, Matrix.det_smul, he, mul_zero])
    let V := Matrix.GeneralLinearGroup.mkOfDetNeZero (N.kind.representative z) hz
    have hp : N.kind.value z hz = Matrix.ProjGenLinGroup.mk M :=
      (pgl_eq_iff_unit_smul_matrix V M).mpr ⟨a, ha.trans hM.symm⟩
    refine ⟨z, hz, ?_⟩
    simp only [conjugatedPencilValue, hp, M, map_mul, map_inv]
    group
  · rintro ⟨z, hz, rfl⟩
    exact N.value_mem hC z hz

theorem PencilGroupKind.value_injective (k : PencilGroupKind) {x y : OnePoint F}
    (hx : k.Valid x) (hy : k.Valid y) (he : k.value x hx = k.value y hy) : x = y := by
  obtain ⟨a, ha⟩ := (pgl_eq_iff_unit_smul_matrix _ _).mp he
  let n (z : OnePoint F) := z.elim 1 id
  let d (z : OnePoint F) : F := z.elim 0 (fun _ ↦ 1)
  let num (M : PencilMatrix F) := match k with
    | .additive => M 0 1
    | .split => M 0 0
    | .circular => M 1 0
  have hd (q p : F) : k.matrix q p 1 1 = p := by cases k <;> rfl
  have hn (q p : F) : num (k.matrix q p) = q := by cases hk : k <;> simp [num, hk,
    PencilGroupKind.matrix]
  have hs (M : PencilMatrix F) : num ((a : F) • M) = (a : F) * num M := by
    cases hk : k <;> simp [num, hk]
  have hrep (z : OnePoint F) : k.representative z = k.matrix (n z) (d z) := by cases z <;> rfl
  change (a : F) • k.representative x = k.representative y at ha
  rw [hrep, hrep] at ha
  have hden : (a : F) * d x = d y := by
    simpa only [Matrix.smul_apply, smul_eq_mul, hd] using
      congrArg (fun M : PencilMatrix F ↦ M 1 1) ha
  have hnum : (a : F) * n x = n y := by simpa only [hs, hn] using congrArg num ha
  cases x <;> cases y <;> simp_all [n, d, a.ne_zero]

variable [Algebra F ℝ]

abbrev realPencilCoordinate {k G X Y} (T : PencilGroupChart (F := F) k G X Y) : PGL(2, ℝ) :=
  Matrix.ProjGenLinGroup.map (algebraMap F ℝ) (Matrix.ProjGenLinGroup.mk T.coordinate)

abbrev realPencilProjectivity (X Y : PencilMatrix F) (u : ℝ) (h : (realPencilValue X Y u).det ≠ 0) :
    PGL(2, ℝ) := Matrix.ProjGenLinGroup.mk (.mkOfDetNeZero _ h)

theorem PencilGroupChart.real_factor {k G X Y} (T : PencilGroupChart (F := F) k G X Y)
    (u : ℝ) (hd : (realPencilValue X Y u).det ≠ 0) :
    let z := realPencilCoordinate T • (u : OnePoint ℝ)
    let Q := Matrix.GeneralLinearGroup.map (algebraMap F ℝ) G
    ∃ hz : k.Valid z, realPencilProjectivity X Y u hd =
      Matrix.ProjGenLinGroup.map (algebraMap F ℝ) (Matrix.ProjGenLinGroup.mk T.leftFactor) *
        conjugatedPencilValue k Q z hz := by
  let f := algebraMap F ℝ
  let Q := Matrix.GeneralLinearGroup.map f G
  let S := Matrix.GeneralLinearGroup.map f T.leftFactor
  let A := Matrix.GeneralLinearGroup.mkOfDetNeZero (realPencilValue X Y u) hd
  let φ := Matrix.GeneralLinearGroup.map f T.coordinate
  let q := φ 0 0 * u + φ 0 1
  let d := φ 1 0 * u + φ 1 1
  let M := Q⁻¹ * S⁻¹ * A * Q
  have hA : (A : PencilMatrix ℝ) * Q = S * ((Q : PencilMatrix ℝ) * k.matrix q d) :=
    T.factor f u
  have hM : (M : PencilMatrix ℝ) = k.matrix q d := by
    change (↑Q⁻¹ : PencilMatrix ℝ) * (↑S⁻¹ : PencilMatrix ℝ) * A * Q = _
    rw [mul_assoc, hA, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul_cancel_left]
  have hm : (k.matrix q d).det ≠ 0 := by rw [← hM]; exact M.det_ne_zero
  let z : OnePoint ℝ := if d = 0 then ∞ else ↑(q / d)
  have hφ : realPencilCoordinate T • (u : OnePoint ℝ) = z := by
    simpa only [realPencilCoordinate, Matrix.ProjGenLinGroup.map_mk, OnePoint.pglMk_smul] using
      (OnePoint.smul_some_eq_ite (g := φ) (k := u))
  obtain ⟨a, ha⟩ := homogeneous_normalization k q d hm
  have hz : k.Valid z := by
    intro he
    exact hm (by rw [← ha, Matrix.det_smul, he, mul_zero])
  let V := Matrix.GeneralLinearGroup.mkOfDetNeZero (k.representative z) hz
  have he : Matrix.ProjGenLinGroup.mk V = Matrix.ProjGenLinGroup.mk M :=
    (pgl_eq_iff_unit_smul_matrix V M).mpr ⟨a, ha.trans hM.symm⟩
  rw [hφ]
  refine ⟨hz, ?_⟩
  change Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk S *
    (Matrix.ProjGenLinGroup.mk Q * Matrix.ProjGenLinGroup.mk V * (Matrix.ProjGenLinGroup.mk Q)⁻¹)
  rw [he]
  simp only [M, map_mul, map_inv]
  group

end LowDimensionalTopology.Geometry.GeodesicRigidity
