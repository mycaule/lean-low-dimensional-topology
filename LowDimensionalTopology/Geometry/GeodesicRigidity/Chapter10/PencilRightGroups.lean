module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.RationalPencilSquare
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Group.Commute.Units

public section
noncomputable section

open Set
open scoped MatrixGroups Polynomial

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F E : Type*} [Field F] [Field E]

private def unitsCommutingWith (C : PencilMatrix F) : Subgroup (GL (Fin 2) F) where
  carrier := {g | Commute C (g : PencilMatrix F)}
  one_mem' := Commute.one_right C
  mul_mem' ha hb := ha.mul_right hb
  inv_mem' ha := ha.units_inv_right

def pencilRightGroup (C : PencilMatrix F) : Subgroup (PGL(2, F)) :=
  (unitsCommutingWith C).map Matrix.ProjGenLinGroup.mk

theorem mem_pencilRightGroup {C : PencilMatrix F} (hC : C ∉ range (Matrix.scalar (Fin 2)))
    {p : PGL(2, F)} : p ∈ pencilRightGroup C ↔
      ∃ g : GL (Fin 2) F, (g : PencilMatrix F) ∈ Submodule.span F {1, C} ∧
        Matrix.ProjGenLinGroup.mk g = p := by
  change (∃ g : GL (Fin 2) F, Commute C (g : PencilMatrix F) ∧
    Matrix.ProjGenLinGroup.mk g = p) ↔ _
  exact exists_congr fun _ ↦ and_congr_left' (commute_fin_two_iff_mem_span_one hC)

private theorem map_scalar_matrix (f : F →+* E) (a : F) :
    f.mapMatrix (Matrix.scalar (Fin 2) a) = Matrix.scalar (Fin 2) (f a) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

theorem map_pencil_generator_not_scalar (f : F →+* E) {C : PencilMatrix F}
    (h : C ∉ range (Matrix.scalar (Fin 2))) : f.mapMatrix C ∉ range (Matrix.scalar (Fin 2)) := by
  rintro ⟨a, he⟩
  have h₀ : a = f (C 0 0) := by
    simpa [Matrix.scalar_apply] using congrArg (fun M : PencilMatrix E ↦ M 0 0) he
  have hm : f.mapMatrix (Matrix.scalar (Fin 2) (C 0 0)) = f.mapMatrix C := by
    rwa [map_scalar_matrix, ← h₀]
  apply h
  refine ⟨C 0 0, Matrix.ext fun i j ↦ f.injective ?_⟩
  exact congrArg (fun M : PencilMatrix E ↦ M i j) hm

private theorem map_smul_matrix (f : F →+* E) (r : F) (C : PencilMatrix F) :
    f.mapMatrix (r • C) = f r • f.mapMatrix C := Matrix.ext fun i j ↦ f.map_mul r (C i j)

private theorem map_mem_span_one (f : F →+* E) {C D : PencilMatrix F}
    (h : C ∈ Submodule.span F {1, D}) : f.mapMatrix C ∈ Submodule.span E {1, f.mapMatrix D} := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h
  apply Submodule.mem_span_pair.mpr
  refine ⟨f a, f b, ?_⟩
  simpa only [map_add, map_smul_matrix, map_one] using congrArg f.mapMatrix hab

theorem map_pencil_span_eq (f : F →+* E) {C D : PencilMatrix F}
    (h : Submodule.span F {1, C} = Submodule.span F {1, D}) :
    Submodule.span E {1, f.mapMatrix C} = Submodule.span E {1, f.mapMatrix D} := by
  apply Submodule.span_eq_span
  · apply Set.pair_subset (Submodule.subset_span (Set.mem_insert _ _))
    exact map_mem_span_one f (h ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · apply Set.pair_subset (Submodule.subset_span (Set.mem_insert _ _))
    exact map_mem_span_one f (h.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

theorem pencilRightGroup_eq_of_span (f : F →+* E) {C D : PencilMatrix F}
    (hC : C ∉ range (Matrix.scalar (Fin 2))) (hD : D ∉ range (Matrix.scalar (Fin 2)))
    (hp : Submodule.span F {1, C} = Submodule.span F {1, D}) :
    pencilRightGroup (f.mapMatrix C) = pencilRightGroup (f.mapMatrix D) := by
  ext p
  rw [mem_pencilRightGroup (map_pencil_generator_not_scalar f hC),
    mem_pencilRightGroup (map_pencil_generator_not_scalar f hD), map_pencil_span_eq f hp]

theorem pencil_span_independent_of_base {X Y : PencilMatrix F}
    (hXY : LinearIndependent F ![X, Y]) {s t : F}
    (hs : (affineMatrixPencil X Y s).det ≠ 0) (ht : (affineMatrixPencil X Y t).det ≠ 0) :
    Submodule.span F {1, pencilGenerator X Y s} = Submodule.span F {1, pencilGenerator X Y t} := by
  let S := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hs
  let T := Matrix.GeneralLinearGroup.mkOfDetNeZero _ ht
  let N := S⁻¹ * T
  let C := pencilGenerator X Y s
  have hN : (N : PencilMatrix F) = 1 + (t - s) • C := by
    change (↑S⁻¹ : PencilMatrix F) * affineMatrixPencil X Y t = _
    rw [Matrix.coe_units_inv]
    exact normalized_affine_matrix_pencil X Y s t hs
  have hc : Commute C (N : PencilMatrix F) := by
    change C * (N : PencilMatrix F) = (N : PencilMatrix F) * C
    rw [hN, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one]
  have hCs : C = (↑S⁻¹ : PencilMatrix F) * X := by
    simp only [C, pencilGenerator, Matrix.coe_units_inv,
      show (S : PencilMatrix F) = affineMatrixPencil X Y s from rfl]
  have hCt : pencilGenerator X Y t = (↑T⁻¹ : PencilMatrix F) * X := by
    simp only [pencilGenerator, Matrix.coe_units_inv,
      show (T : PencilMatrix F) = affineMatrixPencil X Y t from rfl]
  have hg : N⁻¹ * S⁻¹ = T⁻¹ := by dsimp [N]; group
  have he : (↑N⁻¹ : PencilMatrix F) * C = pencilGenerator X Y t := by
    rw [hCs, hCt, ← mul_assoc, ← Units.val_mul, hg]
  apply span_one_eq_of_commute_fin_two (pencilGenerator_not_scalar hXY hs)
    (pencilGenerator_not_scalar hXY ht)
  rw [← he]
  exact hc.units_inv_right.mul_right (Commute.refl C)

private theorem map_affine_matrix_pencil (f : F →+* E) (X Y : PencilMatrix F) (s : F) :
    f.mapMatrix (affineMatrixPencil X Y s) = affineMatrixPencil (f.mapMatrix X) (f.mapMatrix Y)
      (f s) := by simp only [affineMatrixPencil, map_add, map_smul_matrix]

private theorem map_pencilGenerator (f : F →+* E) {X Y : PencilMatrix F} {s : F}
    (hs : (affineMatrixPencil X Y s).det ≠ 0) : f.mapMatrix (pencilGenerator X Y s) =
      pencilGenerator (f.mapMatrix X) (f.mapMatrix Y) (f s) := by
  let A := affineMatrixPencil X Y s
  have hinv : (f.mapMatrix A)⁻¹ = f.mapMatrix A⁻¹ := Matrix.inv_eq_left_inv (by
    rw [← map_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hs), map_one])
  simp only [pencilGenerator, ← map_affine_matrix_pencil, map_mul, hinv, A]

theorem right_groups_in_a_square [CharZero F] {K : Type*} [Field K] (ι : F →+* K) (f : F →+* E)
    (X Y Z W : PencilMatrix F) (L R : PencilMatrix K[X]) (hXY : LinearIndependent F ![X, Y])
    (hZW : LinearIndependent F ![Z, W]) (hL : L.det ≠ 0) (hR : R.det ≠ 0)
    (hsquare : RationalPencilSquare (ι.mapMatrix X) (ι.mapMatrix Y) (ι.mapMatrix Z)
      (ι.mapMatrix W) L R) {s t : F}
    (hA : (affineMatrixPencil X Y s).det ≠ 0) (hB : (affineMatrixPencil Z W t).det ≠ 0) :
    Commute (pencilGenerator X Y s) (pencilGenerator Z W t) ∧
      Submodule.span F {1, pencilGenerator X Y s} =
        Submodule.span F {1, pencilGenerator Z W t} ∧
      pencilRightGroup (f.mapMatrix (pencilGenerator X Y s)) =
        pencilRightGroup (f.mapMatrix (pencilGenerator Z W t)) := by
  have regular {U V : PencilMatrix F} {x : F} (hx : (affineMatrixPencil U V x).det ≠ 0) :
      (affinePencilPolynomial U V).det ≠ 0 := by
    intro he
    apply hx
    rw [← polynomialMatrixAt_affinePencilPolynomial, polynomialMatrixAt, ← RingHom.map_det,
      he, map_zero]
  let : CharZero K := charZero_of_injective_ringHom ι.injective
  obtain ⟨s', hA', hR'⟩ := exists_regular_pencil_base ι X Y R (regular hA) hR
  obtain ⟨t', hB', hL'⟩ := exists_regular_pencil_base ι Z W L (regular hB) hL
  have regularMap {U V : PencilMatrix F} {x : F} (hx : (affineMatrixPencil U V x).det ≠ 0) :
      (affineMatrixPencil (ι.mapMatrix U) (ι.mapMatrix V) (ι x)).det ≠ 0 := by
    rw [← map_affine_matrix_pencil, ← RingHom.map_det]
    exact (map_ne_zero_iff ι ι.injective).mpr hx
  have hcK := commute_generators_of_pencil_square _ _ _ _ L R (regularMap hA') (regularMap hB')
    hL' hR' hsquare.specialize
  have hc' : Commute (pencilGenerator X Y s') (pencilGenerator Z W t') := by
    apply Matrix.map_injective ι.injective
    change ι.mapMatrix (_ * _) = ι.mapMatrix (_ * _)
    simpa only [map_mul, map_pencilGenerator ι hA', map_pencilGenerator ι hB'] using hcK.eq
  have hp' := span_one_eq_of_commute_fin_two
    (pencilGenerator_not_scalar hXY hA') (pencilGenerator_not_scalar hZW hB') hc'
  have hp := (pencil_span_independent_of_base hXY hA hA').trans
    (hp'.trans (pencil_span_independent_of_base hZW hB' hB))
  have hC := pencilGenerator_not_scalar hXY hA
  have hD := pencilGenerator_not_scalar hZW hB
  refine ⟨(commute_fin_two_iff_mem_span_one hC).mpr ?_, hp, pencilRightGroup_eq_of_span f hC hD hp⟩
  rw [hp]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

end LowDimensionalTopology.Geometry.GeodesicRigidity
