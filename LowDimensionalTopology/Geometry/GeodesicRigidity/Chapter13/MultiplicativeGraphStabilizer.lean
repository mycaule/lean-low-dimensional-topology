module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.ProjectiveLineAgreement
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter04.CountableBranches
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

public section

open Set
open scoped MatrixGroups OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

private abbrev unitPoint (z : ℂˣ) : OnePoint ℂ := ((z : ℂ) : OnePoint ℂ)

private theorem unitPoint_injective : Function.Injective unitPoint :=
  OnePoint.coe_injective.comp Units.val_injective

private noncomputable def unitScaling (u : ℂˣ) : PGL(2, ℂ) :=
  Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(u : ℂ), 0; 0, 1] (by simp))

private theorem unitScaling_smul_unit (u z : ℂˣ) :
    unitScaling u • unitPoint z = unitPoint (z * u) := by
  simp [unitScaling, unitPoint, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero,
    mul_comm]

private theorem unitScaling_smul_zero (u : ℂˣ) :
    unitScaling u • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  simp [unitScaling, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]

private theorem unitScaling_smul_infty (u : ℂˣ) : unitScaling u • (∞ : OnePoint ℂ) = ∞ := by
  rw [unitScaling, OnePoint.pglMk_smul]
  exact OnePoint.smul_infty_eq_self_iff.mpr rfl

private noncomputable def multiplicativeTranslate (P : PGL(2, ℂ)) (u v : ℂˣ) : PGL(2, ℂ) :=
  unitScaling v * P * unitScaling u⁻¹

private theorem multiplicativeTranslate_smul {P : PGL(2, ℂ)} {z w : ℂˣ} (u v : ℂˣ)
    (h : P • unitPoint z = unitPoint w) :
    multiplicativeTranslate P u v • unitPoint (z * u) = unitPoint (w * v) := by
  simp only [multiplicativeTranslate, mul_smul, unitScaling_smul_unit, mul_inv_cancel_right, h]

private theorem global_multiplicative_cover_of_local {ι : Type*} (H : AddChar ℝ ℂˣ) (a : ℝ)
    {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty) (M : ι → PGL(2, ℂ))
    (hcover : ∀ x ∈ J, ∃ i, M i • unitPoint (H x) = unitPoint (H (a * x))) :
    ∃ F : ℚ × ι → PGL(2, ℂ), ∀ x : ℝ, ∃ j, F j • unitPoint (H x) = unitPoint (H (a * x)) := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨l, r, hzr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hz)
  refine ⟨fun k ↦ multiplicativeTranslate (M k.2) (H (k.1 : ℝ)) (H (a * (k.1 : ℝ))), ?_⟩
  intro x
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_sub_left (hzr.1.trans hzr.2) x)
  obtain ⟨i, hi⟩ := hcover (x - (q : ℝ)) (hsub ⟨by linarith, by linarith⟩)
  refine ⟨(q, i), ?_⟩
  simpa only [← H.map_add_eq_mul, ← mul_add, sub_add_cancel] using
    multiplicativeTranslate_smul (H (q : ℝ)) (H (a * (q : ℝ))) hi

private theorem exists_branch_with_countable_translates {ι : Type*} [Countable ι]
    (H : AddChar ℝ ℂˣ) (hH : ¬ (range H).Countable) (a : ℝ) (F : ι → PGL(2, ℂ))
    (hcover : ∀ x : ℝ, ∃ j, F j • unitPoint (H x) = unitPoint (H (a * x))) :
    ∃ P : PGL(2, ℂ), ∀ s : ℝ, ∃ j, multiplicativeTranslate P (H s) (H (a * s)) = F j := by
  let hits (i : ι) : Set ℂˣ := {z | ∃ x : ℝ, H x = z ∧ F i • unitPoint z = unitPoint (H (a * x))}
  have hsub : range H ⊆ ⋃ i, hits i := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := hcover x
    exact mem_iUnion.mpr ⟨i, x, rfl, hi⟩
  obtain ⟨i, hi⟩ := exists_not_countable_inter_of_subset_iUnion hH hsub
  have hunc : ¬ (hits i).Countable := fun hc ↦ hi (hc.mono inter_subset_right)
  refine ⟨F i, fun s ↦ ?_⟩
  by_contra hn
  let P := multiplicativeTranslate (F i) (H s) (H (a * s))
  have hne (j : ι) : P ≠ F j := fun he ↦ hn ⟨j, he⟩
  let coord (z : ℂˣ) := unitPoint (z * H s)
  have hinj : Function.Injective coord := fun _ _ h ↦ mul_right_cancel (unitPoint_injective h)
  have hmaps : MapsTo coord (hits i) {w : OnePoint ℂ | ∃ j, P • w = F j • w} := by
    rintro _ ⟨x, rfl, hx⟩
    obtain ⟨j, hj⟩ := hcover (x + s)
    have hshift := multiplicativeTranslate_smul (H s) (H (a * s)) hx
    refine ⟨j, hshift.trans ?_⟩
    simpa only [mul_add, H.map_add_eq_mul] using hj.symm
  exact hunc (hmaps.countable_of_injOn hinj.injOn (countable_pgl_agreement_with_family F hne))

private theorem exists_unit_of_ne_zero_infty {w : OnePoint ℂ}
    (h₀ : w ≠ ((0 : ℂ) : OnePoint ℂ)) (hInf : w ≠ ∞) : ∃ z : ℂˣ, unitPoint z = w := by
  obtain ⟨r, hr⟩ := OnePoint.ne_infty_iff_exists.mp hInf
  have hn : r ≠ 0 := fun he ↦ h₀ (hr.symm.trans (congrArg ((↑) : ℂ → OnePoint ℂ) he))
  exact ⟨Units.mk0 r hn, hr⟩

private theorem preimage_of_fixed_coordinate {ι : Type*} [Countable ι]
    (H : AddChar ℝ ℂˣ) (hH : ¬ (range H).Countable) (a : ℝ) (F : ι → PGL(2, ℂ))
    (P : PGL(2, ℂ)) (horbit : ∀ s : ℝ, ∃ j, multiplicativeTranslate P (H s) (H (a * s)) = F j)
    (w : OnePoint ℂ) (hw : ∀ v : ℂˣ, unitScaling v • w = w) :
    P⁻¹ • w = ((0 : ℂ) : OnePoint ℂ) ∨ P⁻¹ • w = ∞ := by
  by_contra hn
  obtain ⟨z, hz⟩ := exists_unit_of_ne_zero_infty (fun he ↦ hn (Or.inl he)) (fun he ↦ hn (Or.inr he))
  have hz' : P • unitPoint z = w := eq_inv_smul_iff.mp hz
  let coord (v : ℂˣ) := unitPoint (z * v)
  have hinj : Function.Injective coord := fun _ _ h ↦ mul_left_cancel (unitPoint_injective h)
  have hmaps : MapsTo coord (range H) (range fun j ↦ (F j)⁻¹ • w) := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨j, hj⟩ := horbit s
    refine ⟨j, inv_smul_eq_iff.mpr ?_⟩
    simp only [← hj, coord, multiplicativeTranslate, mul_smul, unitScaling_smul_unit,
      mul_inv_cancel_right, hz', hw]
  exact hH (hmaps.countable_of_injOn hinj.injOn (Set.countable_range _))

private noncomputable def complexReciprocal : PGL(2, ℂ) :=
  Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℂ), 1; 1, 0] (by simp))

private theorem complexReciprocal_zero : complexReciprocal • ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  simp [complexReciprocal, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]

private theorem complexReciprocal_infty :
    complexReciprocal • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  simp [complexReciprocal, OnePoint.smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]

private theorem complexReciprocal_unit (z : ℂˣ) :
    complexReciprocal • unitPoint z = unitPoint z⁻¹ := by
  simp [complexReciprocal, unitPoint, OnePoint.smul_some_eq_ite,
    Matrix.GeneralLinearGroup.mkOfDetNeZero, one_div]

private theorem scaling_or_reciprocal_of_preimages (P : PGL(2, ℂ))
    (hz : P⁻¹ • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∨
      P⁻¹ • ((0 : ℂ) : OnePoint ℂ) = ∞)
    (hi : P⁻¹ • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∨ P⁻¹ • (∞ : OnePoint ℂ) = ∞) :
    ∃ c : ℂˣ, P = unitScaling c ∨ P = unitScaling c * complexReciprocal := by
  have h₀₁ : ((0 : ℂ) : OnePoint ℂ) ≠ unitPoint 1 := OnePoint.coe_injective.ne zero_ne_one
  have hZeroInf := OnePoint.coe_ne_infty (0 : ℂ)
  have hOneInf : unitPoint 1 ≠ ∞ := OnePoint.coe_ne_infty _
  have hdistinct := (MulAction.injective (P⁻¹)).ne hZeroInf
  have havoid (w : OnePoint ℂ) (hw : P⁻¹ • w = ((0 : ℂ) : OnePoint ℂ) ∨ P⁻¹ • w = ∞) :
      P • unitPoint 1 ≠ w := by
    intro he
    have hp := eq_inv_smul_iff.mpr he
    exact hw.elim (fun h ↦ h₀₁ (hp.trans h).symm) (fun h ↦ hOneInf (hp.trans h))
  obtain ⟨c, hc⟩ := exists_unit_of_ne_zero_infty (havoid _ hz) (havoid _ hi)
  refine ⟨c, ?_⟩
  rcases hz with hz | hz
  · have hii := hi.resolve_left (fun h ↦ hdistinct (hz.trans h.symm))
    left
    apply pgl_eq_of_agree_on_three h₀₁ hZeroInf hOneInf
    · simpa only [unitScaling_smul_zero] using (inv_smul_eq_iff.mp hz).symm
    · simpa only [unitScaling_smul_unit, one_mul] using hc.symm
    · simpa only [unitScaling_smul_infty] using (inv_smul_eq_iff.mp hii).symm
  · have hio := hi.resolve_right (fun h ↦ hdistinct (hz.trans h.symm))
    right
    apply pgl_eq_of_agree_on_three h₀₁ hZeroInf hOneInf
    · simpa only [mul_smul, complexReciprocal_zero, unitScaling_smul_infty] using
        (inv_smul_eq_iff.mp hio).symm
    · simpa only [mul_smul, complexReciprocal_unit, inv_one, unitScaling_smul_unit, one_mul] using
        hc.symm
    · simpa only [mul_smul, complexReciprocal_infty, unitScaling_smul_zero] using
        (inv_smul_eq_iff.mp hz).symm

private theorem not_countable_coefficients {ι : Type*} [Countable ι]
    (H : AddChar ℝ ℂˣ) (hH : ¬ (range H).Countable) {b : ℝ} (hb : b ≠ 0) (c : ℂˣ)
    (F : ι → PGL(2, ℂ)) (h : ∀ s : ℝ, ∃ j, F j • unitPoint 1 = unitPoint (c * H (b * s))) :
    False := by
  let coord (z : ℂˣ) := unitPoint (c * z)
  have hinj : Function.Injective coord := fun _ _ he ↦ mul_left_cancel (unitPoint_injective he)
  have hm : MapsTo coord (range H) (range fun j ↦ F j • unitPoint 1) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := h (b⁻¹ * x)
    exact ⟨j, by simpa only [coord, ← mul_assoc, mul_inv_cancel₀ hb, one_mul] using hj⟩
  exact hH (hm.countable_of_injOn hinj.injOn (Set.countable_range _))

theorem not_mobius_cover_of_multiplicative_scaling {ι : Type*} [Countable ι]
    (H : AddChar ℝ ℂˣ) (himage : ∀ l r : ℝ, l < r → ¬ (H '' Ioo l r).Countable)
    {a : ℝ} (ha : a ≠ 1) (ha' : a ≠ -1) {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty)
    (M : ι → PGL(2, ℂ)) :
    ¬ ∀ x ∈ J, ∃ i, M i • ((H x : ℂ) : OnePoint ℂ) = ((H (a * x) : ℂ) : OnePoint ℂ) := by
  intro hcover
  have hH : ¬ (range H).Countable := fun h ↦
    himage 0 1 zero_lt_one (h.mono (image_subset_range H (Ioo 0 1)))
  obtain ⟨F, hF⟩ := global_multiplicative_cover_of_local H a hJ hne M hcover
  obtain ⟨P, hP⟩ := exists_branch_with_countable_translates H hH a F hF
  have hz := preimage_of_fixed_coordinate H hH a F P hP _ unitScaling_smul_zero
  have hi := preimage_of_fixed_coordinate H hH a F P hP _ unitScaling_smul_infty
  obtain ⟨c, hcase⟩ := scaling_or_reciprocal_of_preimages P hz hi
  rcases hcase with hp | hp
  · apply not_countable_coefficients H hH (sub_ne_zero.mpr ha) c F
    intro s
    obtain ⟨j, hj⟩ := hP s
    refine ⟨j, ?_⟩
    simp only [← hj, multiplicativeTranslate, hp, mul_smul, unitScaling_smul_unit, one_mul,
      sub_mul, H.map_sub_eq_div, div_eq_mul_inv]
    apply congrArg unitPoint
    ac_rfl
  · have hb : a + 1 ≠ 0 := fun h ↦ ha' (by linarith)
    apply not_countable_coefficients H hH hb c F
    intro s
    obtain ⟨j, hj⟩ := hP s
    refine ⟨j, ?_⟩
    simp only [← hj, multiplicativeTranslate, hp, mul_smul, unitScaling_smul_unit,
      complexReciprocal_unit, one_mul, inv_inv, add_mul, H.map_add_eq_mul]
    apply congrArg unitPoint
    ac_rfl

theorem not_mobius_cover_of_countable_character_error {ι : Type*} [Countable ι]
    (H : AddChar ℝ ℂˣ) (himage : ∀ l u : ℝ, l < u → ¬ (H '' Ioo l u).Countable)
    {I K : Set ℝ} (hKI : K ⊆ I) (η : I → ℂˣ) {D : Set ℂˣ} (hD : D.Countable)
    (hη : ∀ t : I, (t : ℝ) ∈ K → ∃ d ∈ D, η t = H t * d)
    {a : ℝ} (ha : a ≠ 1) (ha' : a ≠ -1) {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty)
    (hs : J ⊆ K) (ht : MapsTo (a * ·) J K) (M : ι → PGL(2, ℂ)) :
    ¬ ∀ x (hx : x ∈ J), ∃ i,
      M i • ((η ⟨x, hKI (hs hx)⟩ : ℂ) : OnePoint ℂ) =
        ((η ⟨a * x, hKI (ht hx)⟩ : ℂ) : OnePoint ℂ) := by
  intro hcover
  let : Countable D := hD.to_subtype
  let F (k : ι × D × D) := multiplicativeTranslate (M k.1) (k.2.1 : ℂˣ)⁻¹ (k.2.2 : ℂˣ)⁻¹
  apply not_mobius_cover_of_multiplicative_scaling H himage ha ha' hJ hne F
  intro x hx
  obtain ⟨d, hd, hd'⟩ := hη ⟨x, hKI (hs hx)⟩ (hs hx)
  obtain ⟨e, he, he'⟩ := hη ⟨a * x, hKI (ht hx)⟩ (ht hx)
  obtain ⟨i, hi⟩ := hcover x hx
  rw [hd', he'] at hi
  refine ⟨(i, ⟨d, hd⟩, ⟨e, he⟩), ?_⟩
  simpa only [F, mul_inv_cancel_right] using multiplicativeTranslate_smul d⁻¹ e⁻¹ hi

end LowDimensionalTopology.Geometry.GeodesicRigidity
