module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.CommonPencilBase
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.PencilSumComparison

public section
noncomputable section

open Set
open scoped MatrixGroups OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F ι : Type*} [Field F] [Algebra F ℝ] {X Y : ι → PencilMatrix F} {h : ℝ → ℝ} {ε : ℝ}

abbrev CommonPencilBase.domain (B : CommonPencilBase X Y h ε) := Ioo (-B.radius) B.radius

abbrev CommonPencilBase.generator (B : CommonPencilBase X Y h ε) :=
  basePencilGenerator (X B.anchor) (Y B.anchor)

abbrev CommonPencilBase.rightGroup (B : CommonPencilBase X Y h ε) :=
  realPencilRightGroup (X B.anchor) (Y B.anchor)

theorem CommonPencilBase.generator_not_scalar [CharZero F] (B : CommonPencilBase X Y h ε) :
    B.generator ∉ range (Matrix.scalar (Fin 2)) :=
  pencilGenerator_not_scalar B.anchor_independent (pencilBase_regular B.anchor_realizes.det_ne_zero)

theorem CommonPencilBase.rightGroup_commutes [CharZero F] (B : CommonPencilBase X Y h ε) :
    ∀ x ∈ B.rightGroup, ∀ y ∈ B.rightGroup, Commute x y := fun _ hx _ hy ↦
  commute_of_mem_pencil_right_group (map_pencil_generator_not_scalar _ B.generator_not_scalar) hx hy

theorem CommonPencilBase.rightGroup_commutative [CharZero F] (B : CommonPencilBase X Y h ε) :
    IsMulCommutative B.rightGroup :=
  IsMulCommutative.of_setLike_mul_comm fun x hx y hy ↦ (B.rightGroup_commutes x hx y hy).eq

abbrev CommonPencilBase.Used (B : CommonPencilBase X Y h ε) (i : ι) : Prop :=
  ∃ t ∈ B.domain, t ∉ B.exceptions ∧ realizesPencil (X i) (Y i) (h t) (h B.x₀) (h (B.x₀ + t))

structure CommonPencilCoordinates (B : CommonPencilBase X Y h ε) where
  normal : PencilNormalForm B.generator
  charts : ∀ i, B.Used i → PencilGroupChart normal.kind normal.basis (X i) (Y i)

variable {B : CommonPencilBase X Y h ε}

theorem common_pencil_coordinates [CharZero F] [IsRealClosed F] (B : CommonPencilBase X Y h ε) :
    Nonempty (CommonPencilCoordinates B) := by
  classical
  obtain ⟨N⟩ := exists_pencil_normal_form B.generator_not_scalar
  refine ⟨⟨N, fun i hi ↦ Classical.choice ?_⟩⟩
  obtain ⟨t, ht, hte, hr⟩ := hi
  obtain ⟨hi, hp, _⟩ := (B.good t ht hte).2.2 i hr
  apply N.chart_of_mem_span (pencilBase _ _) (pencilBase_regular hr.det_ne_zero) hi
  rw [hp]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

def CommonPencilBase.actualIndex (B : CommonPencilBase X Y h ε) (t : B.domain)
    (ht : (t : ℝ) ∉ B.exceptions) : ι := (B.good t t.2 ht).2.1.choose

theorem CommonPencilBase.actual_realizes (B : CommonPencilBase X Y h ε) (t : B.domain)
    (ht : (t : ℝ) ∉ B.exceptions) :
    realizesPencil (X (B.actualIndex t ht)) (Y (B.actualIndex t ht)) (h t) (h B.x₀)
      (h (B.x₀ + t)) := (B.good t t.2 ht).2.1.choose_spec

@[expose] def CommonPencilCoordinates.atGood (T : CommonPencilCoordinates B) (t : B.domain)
    (ht : (t : ℝ) ∉ B.exceptions) :
    PencilGroupChart T.normal.kind T.normal.basis
      (X (B.actualIndex t ht)) (Y (B.actualIndex t ht)) :=
  T.charts _ ⟨t, t.2, ht, B.actual_realizes t ht⟩

def CommonPencilCoordinates.parameter (T : CommonPencilCoordinates B) (t : B.domain) :
    OnePoint ℝ := by
  classical
  exact if ht : (t : ℝ) ∉ B.exceptions then
    realPencilCoordinate (T.atGood t ht) • (h t : OnePoint ℝ)
    else (T.normal.kind.identityParameter (F := ℝ) : OnePoint ℝ)

theorem CommonPencilCoordinates.parameter_of_good (T : CommonPencilCoordinates B) (t : B.domain)
    (ht : (t : ℝ) ∉ B.exceptions) :
    T.parameter t = realPencilCoordinate (T.atGood t ht) • (h t : OnePoint ℝ) := by
  rw [CommonPencilCoordinates.parameter, dite_eq_left ht]

theorem CommonPencilCoordinates.valid (T : CommonPencilCoordinates B) (t : B.domain) :
    T.normal.kind.Valid (T.parameter t) := by
  classical
  by_cases ht : (t : ℝ) ∉ B.exceptions
  · rw [T.parameter_of_good t ht]
    exact ((T.atGood t ht).real_factor (h t) (B.actual_realizes t ht).choose).choose
  · simpa only [CommonPencilCoordinates.parameter, dite_eq_right ht] using
      T.normal.kind.valid_identity (F := ℝ)

def CommonPencilCoordinates.value [CharZero F] (T : CommonPencilCoordinates B) (t : B.domain) :
    B.rightGroup :=
  ⟨conjugatedPencilValue T.normal.kind
      (Matrix.GeneralLinearGroup.map (algebraMap F ℝ) T.normal.basis) (T.parameter t) (T.valid t),
    (T.normal.map (algebraMap F ℝ)).value_mem
      (map_pencil_generator_not_scalar _ B.generator_not_scalar) _ (T.valid t)⟩

theorem CommonPencilCoordinates.coe_value [CharZero F] (T : CommonPencilCoordinates B) (t : B.domain) :
    (T.value t : PGL(2, ℝ)) = conjugatedPencilValue T.normal.kind
      (Matrix.GeneralLinearGroup.map (algebraMap F ℝ) T.normal.basis) (T.parameter t) (T.valid t) := by
  rw [CommonPencilCoordinates.value]

theorem CommonPencilCoordinates.actual_factor [CharZero F] (T : CommonPencilCoordinates B)
    (t : B.domain) (ht : (t : ℝ) ∉ B.exceptions) :
    realPencilProjectivity _ _ (h t) (B.actual_realizes t ht).choose =
      Matrix.ProjGenLinGroup.map (algebraMap F ℝ)
        (Matrix.ProjGenLinGroup.mk (T.atGood t ht).leftFactor) * T.value t := by
  obtain ⟨hz, he⟩ := (T.atGood t ht).real_factor (h t) (B.actual_realizes t ht).choose
  simpa only [CommonPencilCoordinates.value, T.parameter_of_good t ht] using he

theorem CommonPencilCoordinates.normalized_mem [CharZero F] (T : CommonPencilCoordinates B)
    {i : ι} (hi : B.Used i) (u : ℝ) (hd : (realPencilValue (X i) (Y i) u).det ≠ 0) :
    (Matrix.ProjGenLinGroup.map (algebraMap F ℝ)
      (Matrix.ProjGenLinGroup.mk (T.charts i hi).leftFactor))⁻¹ *
      realPencilProjectivity (X i) (Y i) u hd ∈ B.rightGroup := by
  obtain ⟨hz, he⟩ := (T.charts i hi).real_factor u hd
  rw [he, inv_mul_cancel_left]
  exact (T.normal.map (algebraMap F ℝ)).value_mem
    (map_pencil_generator_not_scalar _ B.generator_not_scalar) _ hz

omit [Algebra F ℝ] in
private theorem pgl_countable_of_countable_field [Countable F] : Countable (PGL(2, F)) := by
  let : Countable (PencilMatrix F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  let : Countable (GL (Fin 2) F) := Units.val_injective.countable
  exact Matrix.ProjGenLinGroup.mk_surjective.countable

def CommonPencilBase.coefficientSubgroup (B : CommonPencilBase X Y h ε) : Subgroup B.rightGroup :=
  (Matrix.ProjGenLinGroup.map (n := Fin 2) (algebraMap F ℝ)).range.comap B.rightGroup.subtype

theorem CommonPencilBase.mem_coefficientSubgroup (B : CommonPencilBase X Y h ε) (u : B.rightGroup) :
    u ∈ B.coefficientSubgroup ↔ (u : PGL(2, ℝ)) ∈
      (Matrix.ProjGenLinGroup.map (n := Fin 2) (algebraMap F ℝ)).range := Iff.rfl

theorem CommonPencilBase.coefficientSubgroup_countable [Countable F]
    (B : CommonPencilBase X Y h ε) :
    (B.coefficientSubgroup : Set B.rightGroup).Countable := by
  let : Countable (PGL(2, F)) := pgl_countable_of_countable_field
  exact (Set.countable_range (Matrix.ProjGenLinGroup.map (n := Fin 2) (algebraMap F ℝ))).preimage
    (f := Subtype.val) Subtype.val_injective

private def translateParameter (x y : ℝ) : PGL(2, ℝ) :=
  projectivizeMatrix !![1, y - x; 0, 1] (by simp [Matrix.det_fin_two])

private theorem translateParameter_apply (x y : ℝ) :
    translateParameter x y • (x : OnePoint ℝ) = (y : OnePoint ℝ) := by
  simp [translateParameter, projectivizeMatrix, OnePoint.smul_some_eq_ite,
    Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem CommonPencilCoordinates.countable_charts [Countable F] (T : CommonPencilCoordinates B) :
    ∃ C : Set (PGL(2, ℝ)), C.Countable ∧
      ∀ t : B.domain, ∃ p ∈ C, T.parameter t = p • (h t : OnePoint ℝ) := by
  classical
  let : Countable (PGL(2, F)) := pgl_countable_of_countable_field
  let : Countable B.exceptions := B.exceptions_countable.to_subtype
  let j := Matrix.ProjGenLinGroup.map (n := Fin 2) (algebraMap F ℝ)
  let e (t : B.exceptions) := translateParameter (h t) T.normal.kind.identityParameter
  refine ⟨range j ∪ range e, (Set.countable_range _).union (Set.countable_range _), fun t ↦ ?_⟩
  by_cases ht : (t : ℝ) ∈ B.exceptions
  · refine ⟨e ⟨t, ht⟩, Or.inr ⟨⟨t, ht⟩, rfl⟩, ?_⟩
    simpa only [CommonPencilCoordinates.parameter, dite_eq_right (not_not_intro ht), e] using
      (translateParameter_apply (h t) (T.normal.kind.identityParameter (F := ℝ))).symm
  · exact ⟨realPencilCoordinate (T.atGood t ht), Or.inl ⟨_, rfl⟩, T.parameter_of_good t ht⟩

theorem CommonPencilCoordinates.countable_fibers [Countable F] (T : CommonPencilCoordinates B)
    (hfib : ∀ y, (B.domain ∩ h ⁻¹' {y}).Countable) (z : OnePoint ℝ) :
    (T.parameter ⁻¹' {z}).Countable := by
  obtain ⟨C, hc, he⟩ := T.countable_charts
  let : Countable C := hc.to_subtype
  let S (p : C) := {t : B.domain | p.val • (h t : OnePoint ℝ) = z}
  have hs (p : C) : (S p).Countable := by
    rcases eq_empty_or_nonempty (S p) with hempty | ⟨t₀, ht₀⟩
    · rw [hempty]
      exact Set.countable_empty
    · have hm : MapsTo Subtype.val (S p) (B.domain ∩ h ⁻¹' {h t₀}) := by
        intro t ht
        exact ⟨t.2, OnePoint.coe_injective
          ((MulAction.injective (p : PGL(2, ℝ))) (ht.trans ht₀.symm))⟩
      exact hm.countable_of_injOn Subtype.val_injective.injOn (hfib (h t₀))
  apply (Set.countable_iUnion hs).mono
  intro t ht
  obtain ⟨p, hp, hpt⟩ := he t
  exact mem_iUnion.mpr ⟨⟨p, hp⟩, hpt.symm.trans ht⟩

theorem CommonPencilCoordinates.countable_value_fibers [CharZero F] [Countable F]
    (T : CommonPencilCoordinates B) (hfib : ∀ y, (B.domain ∩ h ⁻¹' {y}).Countable)
    (v : B.rightGroup) : (T.value ⁻¹' {v}).Countable := by
  rcases eq_empty_or_nonempty (T.value ⁻¹' {v}) with he | ⟨t₀, ht₀⟩
  · rw [he]
    exact Set.countable_empty
  · apply (T.countable_fibers hfib (T.parameter t₀)).mono
    intro t ht
    let Q := Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map (algebraMap F ℝ) T.normal.basis)
    have hc : Q * T.normal.kind.value (T.parameter t) (T.valid t) * Q⁻¹ =
        Q * T.normal.kind.value (T.parameter t₀) (T.valid t₀) * Q⁻¹ :=
      congrArg Subtype.val ((show T.value t = v from ht).trans ht₀.symm)
    exact T.normal.kind.value_injective _ _ (mul_left_cancel (mul_right_cancel hc))

theorem CommonPencilCoordinates.inherit_local_charts [Countable F] (T : CommonPencilCoordinates B)
    (s : Set (B.domain × B.domain)) (N : Set (PGL(2, ℝ))) (hN : N.Countable)
    (hs : ∀ q ∈ s, ∃ n ∈ N, (h q.2 : OnePoint ℝ) = n • (h q.1 : OnePoint ℝ)) :
    ∃ D : Set (PGL(2, ℝ)), D.Countable ∧
      ∀ q ∈ s, ∃ d ∈ D, T.parameter q.2 = d • T.parameter q.1 := by
  obtain ⟨C, hc, he⟩ := T.countable_charts
  let : Countable C := hc.to_subtype
  let : Countable N := hN.to_subtype
  let φ (p : C × N × C) := p.1.val * p.2.1.val * p.2.2.val⁻¹
  refine ⟨range φ, Set.countable_range φ, fun q hq ↦ ?_⟩
  obtain ⟨a, ha, hqa⟩ := he q.1
  obtain ⟨b, hb, hqb⟩ := he q.2
  obtain ⟨n, hn, hqn⟩ := hs q hq
  refine ⟨φ (⟨b, hb⟩, ⟨n, hn⟩, ⟨a, ha⟩), ⟨_, rfl⟩, ?_⟩
  simp only [φ, hqb, hqn, hqa, mul_smul, inv_smul_smul]

end LowDimensionalTopology.Geometry.GeodesicRigidity
