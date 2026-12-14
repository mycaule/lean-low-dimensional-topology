module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.StandardPencilGroups
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.PencilRealizations

public section
noncomputable section

open Set
open scoped MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F E : Type*} [Field F] [Field E]

private theorem map_pencil_smul (f : F →+* E) (a : F) (A : PencilMatrix F) :
    f.mapMatrix (a • A) = f a • f.mapMatrix A := Matrix.ext fun i j ↦ f.map_mul a (A i j)

@[simp] theorem PencilGroupKind.map_generator (k : PencilGroupKind) (f : F →+* E) :
    f.mapMatrix k.generator = k.generator := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [PencilGroupKind.generator, RingHom.mapMatrix_apply]

@[expose] def PencilNormalForm.map {C : PencilMatrix F} (N : PencilNormalForm C) (f : F →+* E) :
    PencilNormalForm (f.mapMatrix C) where
  kind := N.kind
  basis := Matrix.GeneralLinearGroup.map f N.basis
  shift := f N.shift
  scale := f N.scale
  scale_ne_zero := (map_ne_zero_iff f f.injective).mpr N.scale_ne_zero
  intertwine := by
    change f.mapMatrix C * f.mapMatrix N.basis.val =
      f.mapMatrix N.basis.val * (f N.shift • 1 + f N.scale • N.kind.generator)
    simpa only [map_mul, map_add, map_pencil_smul, map_one, PencilGroupKind.map_generator] using
      congrArg f.mapMatrix N.intertwine

private theorem intertwine_linear {C G J : PencilMatrix F} {s t : F}
    (h : C * G = G * (s • 1 + t • J)) (u v : F) :
    (u • 1 + v • C) * G = G * ((u + v * s) • 1 + (v * t) • J) := by
  simp only [add_mul, Matrix.smul_mul, one_mul, h, mul_add, Matrix.mul_smul, mul_one,
    smul_add, smul_smul, add_smul]
  abel

theorem PencilNormalForm.mem_right_group_iff {C : PencilMatrix F} (N : PencilNormalForm C)
    (hC : C ∉ range (Matrix.scalar (Fin 2))) (p : PGL(2, F)) :
    p ∈ pencilRightGroup C ↔ ∃ (g : GL (Fin 2) F) (q d : F),
      (g : PencilMatrix F) * N.basis = N.basis * N.kind.matrix q d ∧
        Matrix.ProjGenLinGroup.mk g = p := by
  rw [mem_pencilRightGroup hC]
  constructor
  · rintro ⟨g, hg, hp⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hg
    refine ⟨g, N.kind.numerator (a + b * N.shift) (b * N.scale), a + b * N.shift, ?_, hp⟩
    rw [N.kind.matrix_numerator, ← hab]
    exact intertwine_linear N.intertwine a b
  · rintro ⟨g, q, d, he, hp⟩
    let y := match N.kind with
      | .split => q - d
      | _ => q
    have hy : N.kind.numerator d y = q := by cases hk : N.kind <;> simp [y, hk,
      PencilGroupKind.numerator]
    let b := y / N.scale
    let a := d - b * N.shift
    have hb : b * N.scale = y := div_mul_cancel₀ y N.scale_ne_zero
    have ha : a + b * N.shift = d := sub_add_cancel _ _
    have hmul : (a • 1 + b • C) * (N.basis : PencilMatrix F) = g * (N.basis : PencilMatrix F) :=
      (intertwine_linear N.intertwine a b).trans (by
        rw [ha, hb, ← N.kind.matrix_numerator, hy, ← he])
    refine ⟨g, Submodule.mem_span_pair.mpr ⟨a, b, ?_⟩, hp⟩
    simpa only [mul_assoc, Units.mul_inv, mul_one] using
      congrArg (fun M : PencilMatrix F ↦ M * (↑N.basis⁻¹ : PencilMatrix F)) hmul

theorem commute_of_mem_pencil_right_group {C : PencilMatrix F}
    (hC : C ∉ range (Matrix.scalar (Fin 2))) {p q : PGL(2, F)}
    (hp : p ∈ pencilRightGroup C) (hq : q ∈ pencilRightGroup C) : Commute p q := by
  obtain ⟨g, hg, rfl⟩ := (mem_pencilRightGroup hC).mp hp
  obtain ⟨k, hk, rfl⟩ := (mem_pencilRightGroup hC).mp hq
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hg
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hk
  have hcomm : Commute g k := by
    apply Units.ext
    change (g : PencilMatrix F) * k = k * (g : PencilMatrix F)
    rw [← hab, ← hcd]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
    module
  exact hcomm.map Matrix.ProjGenLinGroup.mk

structure PencilGroupChart (k : PencilGroupKind) (G : GL (Fin 2) F) (X Y : PencilMatrix F) where
  base : F
  regular : (affineMatrixPencil X Y base).det ≠ 0
  diagonal : F
  direction : F
  direction_ne_zero : direction ≠ 0
  intertwine : pencilGenerator X Y base * (G : PencilMatrix F) =
    G.val * (diagonal • (1 : PencilMatrix F) + direction • k.generator)

theorem PencilNormalForm.chart_of_mem_span {C X Y : PencilMatrix F} (N : PencilNormalForm C)
    (s : F) (hs : (affineMatrixPencil X Y s).det ≠ 0) (hi : LinearIndependent F ![X, Y])
    (hm : pencilGenerator X Y s ∈ Submodule.span F {1, C}) :
    Nonempty (PencilGroupChart N.kind N.basis X Y) := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
  have hb : b ≠ 0 := by
    intro hz
    apply pencilGenerator_not_scalar hi hs
    refine ⟨a, ?_⟩
    simpa only [hz, zero_smul, add_zero, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply] using hab
  refine ⟨⟨s, hs, a + b * N.shift, b * N.scale, mul_ne_zero hb N.scale_ne_zero, ?_⟩⟩
  rw [← hab]
  exact intertwine_linear N.intertwine a b

private def coordinateMatrix (k : PencilGroupKind) (a b s : F) : PencilMatrix F :=
  match k with
  | .split => !![a + b, 1 - (a + b) * s; a, 1 - a * s]
  | _ => !![b, -b * s; a, 1 - a * s]

private theorem coordinateMatrix_det (k : PencilGroupKind) (a b s : F) :
    (coordinateMatrix k a b s).det = b := by
  cases k <;> simp [coordinateMatrix, Matrix.det_fin_two] <;> ring

def PencilGroupChart.coordinate {k G X Y} (T : PencilGroupChart (F := F) k G X Y) :
    GL (Fin 2) F := .mkOfDetNeZero (coordinateMatrix k T.diagonal T.direction T.base)
      (by rw [coordinateMatrix_det]; exact T.direction_ne_zero)

def PencilGroupChart.leftFactor {k G X Y} (T : PencilGroupChart (F := F) k G X Y) :
    GL (Fin 2) F := .mkOfDetNeZero _ T.regular

private theorem chart_rows (k : PencilGroupKind) (a b s : F) (f : F →+* E) (u : E) :
    let M := coordinateMatrix k a b s
    let d := 1 + (u - f s) * f a
    let q := (u - f s) * f b
    (f (M 0 0) * u + f (M 0 1) = k.numerator d q) ∧ (f (M 1 0) * u + f (M 1 1) = d) := by
  cases k <;> simp [coordinateMatrix, PencilGroupKind.numerator] <;> constructor <;> ring

theorem PencilGroupChart.factor {k G X Y} (T : PencilGroupChart (F := F) k G X Y)
    (f : F →+* E) (u : E) :
    let φ := Matrix.GeneralLinearGroup.map f T.coordinate
    let S := Matrix.GeneralLinearGroup.map f T.leftFactor
    let Q := Matrix.GeneralLinearGroup.map f G
    affineMatrixPencil (f.mapMatrix X) (f.mapMatrix Y) u * (Q : PencilMatrix E) =
      S.val * (Q.val * k.matrix (φ 0 0 * u + φ 0 1) (φ 1 0 * u + φ 1 1)) := by
  let S := affineMatrixPencil X Y T.base
  let D := pencilGenerator X Y T.base
  let r := u - f T.base
  have hX : S * D = X := Matrix.mul_nonsing_inv_cancel_left S X
    (isUnit_iff_ne_zero.mpr T.regular)
  have hI : f.mapMatrix D * f.mapMatrix (G : PencilMatrix F) =
      f.mapMatrix (G : PencilMatrix F) * (f T.diagonal • 1 + f T.direction • k.generator) := by
    simpa only [map_mul, map_add, map_pencil_smul, map_one, PencilGroupKind.map_generator] using
      congrArg f.mapMatrix T.intertwine
  have hnorm : affineMatrixPencil (f.mapMatrix X) (f.mapMatrix Y) u =
      f.mapMatrix S * (1 + r • f.mapMatrix D) := by
    rw [mul_add, mul_one, Matrix.mul_smul, ← map_mul, hX]
    simp only [S, affineMatrixPencil, map_add, map_pencil_smul, r]
    module
  let M := coordinateMatrix k T.diagonal T.direction T.base
  have hr : f (M 0 0) * u + f (M 0 1) = k.numerator (1 + r * f T.diagonal) (r * f T.direction) ∧
      f (M 1 0) * u + f (M 1 1) = 1 + r * f T.diagonal :=
    chart_rows k T.diagonal T.direction T.base f u
  change _ * f.mapMatrix G.val = f.mapMatrix S * (f.mapMatrix G.val *
    k.matrix (f (M 0 0) * u + f (M 0 1)) (f (M 1 0) * u + f (M 1 1)))
  rw [hnorm, mul_assoc, hr.1, hr.2, k.matrix_numerator]
  apply congrArg (f.mapMatrix S * ·)
  simpa only [one_smul] using intertwine_linear hI 1 r

end LowDimensionalTopology.Geometry.GeodesicRigidity
