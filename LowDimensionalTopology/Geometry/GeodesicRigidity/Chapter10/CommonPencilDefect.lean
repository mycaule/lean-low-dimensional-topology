module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.CommonPencilCoordinates

public section
noncomputable section

open Set
open scoped MatrixGroups OnePoint Polynomial

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F ι : Type*} [Field F] [Algebra F ℝ] [CharZero F]
variable {X Y : ι → PencilMatrix F} {h : ℝ → ℝ} {ε : ℝ} {B : CommonPencilBase X Y h ε}

omit [CharZero F] in
private theorem good_pair_independent (B : CommonPencilBase X Y h ε) (t : B.domain)
    (ht : (t : ℝ) ∉ B.exceptions) : AlgebraicIndependent F ![h B.x₀, h t] := by
  have hw : AlgebraicIndependent F ![h B.x₀] :=
    algebraicIndependent_iff_transcendental.mpr B.base_transcendental
  have hi := independent_base_square (independent_pair hw B.anchor_transcendental)
    (B.good t t.2 ht).1
  let p : Fin 2 → Option (Fin 2) := ![none, some 1]
  have hp : Function.Injective p := by decide
  have he : (fun o : Option (Fin 2) ↦ o.elim (h B.x₀) ![h B.a₀, h t]) ∘ p = ![h B.x₀, h t] := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact hi.comp p hp

private theorem defect_at_independent (T : CommonPencilCoordinates B)
    (hlist : ∀ a b : ℝ, |a| < ε → |b| < ε →
      ∃ i, realizesPencil (X i) (Y i) (h a) (h b) (h (b + a)))
    (a b c : B.domain) (hc : (c : ℝ) = a + b)
    (hae : (a : ℝ) ∉ B.exceptions) (hbe : (b : ℝ) ∉ B.exceptions)
    (hce : (c : ℝ) ∉ B.exceptions)
    (hi : AlgebraicIndependent F (fun o : Option (Fin 2) ↦ o.elim (h B.x₀) ![h a, h b])) :
    T.value c * (T.value a)⁻¹ * (T.value b)⁻¹ ∈ B.coefficientSubgroup := by
  let f := algebraMap F ℝ
  let j := Matrix.ProjGenLinGroup.map (n := Fin 2) f
  let A := B.actualIndex a hae
  let D := B.actualIndex b hbe
  let C := B.actualIndex c hce
  let Pa := Matrix.ProjGenLinGroup.mk (T.atGood a hae).leftFactor
  let Pb := Matrix.ProjGenLinGroup.mk (T.atGood b hbe).leftFactor
  let Pc := Matrix.ProjGenLinGroup.mk (T.atGood c hce).leftFactor
  let α (t : B.domain) : PGL(2, ℝ) := T.value t
  have hA := B.actual_realizes a hae
  have hD := B.actual_realizes b hbe
  have hC : realizesPencil (X C) (Y C) (h c) (h B.x₀) (h ((B.x₀ + a) + b)) := by
    simpa only [hc, add_assoc] using B.actual_realizes c hce
  have small (t : B.domain) : |(t : ℝ)| < ε :=
    abs_lt.mpr ⟨by linarith [t.2.1, B.radius_lt, B.radius_pos],
      by linarith [t.2.2, B.radius_lt, B.radius_pos]⟩
  have small_at (t : B.domain) : |B.x₀ + t| < ε :=
    abs_lt.mpr ⟨by linarith [t.2.1, B.x₀_mem.1, B.radius_lt, B.radius_pos],
      by linarith [t.2.2, B.x₀_mem.2, B.radius_lt, B.radius_pos]⟩
  obtain ⟨l, hl⟩ := hlist b (B.x₀ + a) (small b) (small_at a)
  obtain ⟨r, hr'⟩ := hlist a (B.x₀ + b) (small a) (small_at b)
  have hr : realizesPencil (X r) (Y r) (h a) (h (B.x₀ + b)) (h ((B.x₀ + a) + b)) := by
    simpa only [add_right_comm B.x₀ b.val a.val] using hr'
  obtain ⟨m, hm'⟩ := hlist a b (small a) (small b)
  have hm : realizesPencil (X m) (Y m) (h a) (h b) (h c) := by
    simpa only [hc, add_comm (b : ℝ) (a : ℝ)] using hm'
  have square := rational_square_of_four_realizations _ _ _ _ _ _ _ _ hi hA hD hl hr
  have hlR : (realPolynomialMatrix (affinePencilPolynomial (X l) (Y l)) (h b)).det ≠ 0 :=
    (realPolynomialMatrix_affine (X l) (Y l) (h b)).symm ▸ hl.choose
  have hrR : (realPolynomialMatrix (affinePencilPolynomial (X r) (Y r)) (h a)).det ≠ 0 :=
    (realPolynomialMatrix_affine (X r) (Y r) (h a)).symm ▸ hr.choose
  obtain ⟨P, hP⟩ := separated_pencil_product square hD.det_ne_zero hl.det_ne_zero
    Pa Pb B.rightGroup B.rightGroup_commutes
    (by simpa only [Pa, CommonPencilCoordinates.atGood] using
      T.normalized_mem (i := A) ⟨a, a.2, hae, hA⟩)
    (by simpa only [Pb, CommonPencilCoordinates.atGood] using
      T.normalized_mem (i := D) ⟨b, b.2, hbe, hD⟩)
  have hP'' : realPencilProjectivity (X l) (Y l) (h b) hl.choose *
      realPencilProjectivity (X A) (Y A) (h a) hA.choose = j P * α a * α b := by
    have ha : realPencilProjectivity (X A) (Y A) (h a) hA.choose = j Pa * α a :=
      T.actual_factor a hae
    have hb : realPencilProjectivity (X D) (Y D) (h b) hD.choose = j Pb * α b :=
      T.actual_factor b hbe
    calc
      _ = j P * ((j Pa)⁻¹ * realPencilProjectivity (X A) (Y A) (h a) hA.choose) *
          ((j Pb)⁻¹ * realPencilProjectivity (X D) (Y D) (h b) hD.choose) := by
        simpa only [realPolynomialMatrix_affine] using hP (h a) (h b) hA.choose hD.choose hlR hrR
      _ = _ := by simp only [ha, hb, inv_mul_cancel_left]
  have hthird := pencil_sum_comparison _ _ _ _ _ _ _ _ hi hA hl hm hC hA.choose hl.choose hC.choose
  have hPc : j Pc * α c = j P * α a * α b :=
    (T.actual_factor c hce).symm.trans (hthird.symm.trans hP'')
  have hab := B.rightGroup_commutes (α a) (T.value a).2 (α b) (T.value b).2
  have hswap : j Pc * α c = j P * α b * α a := by
    simpa only [mul_assoc, hab.eq] using hPc
  apply (B.mem_coefficientSubgroup _).mpr
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  change α c * (α a)⁻¹ * (α b)⁻¹ ∈ j.range
  apply MonoidHom.mem_range.mpr
  refine ⟨Pc⁻¹ * P, Eq.symm ?_⟩
  calc
    α c * (α a)⁻¹ * (α b)⁻¹ = (j Pc)⁻¹ * (j Pc * α c) * (α a)⁻¹ * (α b)⁻¹ := by group
    _ = j (Pc⁻¹ * P) := by rw [hswap, map_mul, map_inv]; group

theorem CommonPencilCoordinates.generic_defect [Countable F] (T : CommonPencilCoordinates B)
    (hfib : ∀ y, (B.domain ∩ h ⁻¹' {y}).Countable)
    (hlist : ∀ a b : ℝ, |a| < ε → |b| < ε →
      ∃ i, realizesPencil (X i) (Y i) (h a) (h b) (h (b + a)))
    (a : B.domain) (ha : (a : ℝ) ∉ B.exceptions) :
    ∃ N : Set ℝ, N.Countable ∧ ∀ (b : B.domain) (hc : (a : ℝ) + b ∈ B.domain),
      (b : ℝ) ∉ N → T.value ⟨(a : ℝ) + b, hc⟩ * (T.value a)⁻¹ * (T.value b)⁻¹ ∈
        B.coefficientSubgroup := by
  let K := IntermediateField.adjoin F (range ![h B.x₀, h a])
  have hp := good_pair_independent B a ha
  let : Countable K := countable_generic_field hp
  let D := B.domain ∩ h ⁻¹' {v : ℝ | IsAlgebraic K v}
  have hD : D.Countable := countable_preimage_on (Set.Subset.rfl) hfib (Algebraic.countable K ℝ)
  let N := (B.exceptions ∪ (fun b : ℝ ↦ (a : ℝ) + b) ⁻¹' B.exceptions) ∪ D
  have hN : N.Countable := (B.exceptions_countable.union
    (B.exceptions_countable.preimage (f := fun b : ℝ ↦ (a : ℝ) + b)
      (fun _ _ he ↦ add_left_cancel he))).union hD
  refine ⟨N, hN, fun b hc hn ↦ ?_⟩
  have hb : (b : ℝ) ∉ B.exceptions := fun h ↦ hn (Or.inl (Or.inl h))
  have he : (a : ℝ) + b ∉ B.exceptions := fun h ↦ hn (Or.inl (Or.inr h))
  have hv : Transcendental K (h b) := fun h ↦ hn (Or.inr ⟨b.2, h⟩)
  exact defect_at_independent T hlist a b ⟨(a : ℝ) + b, hc⟩ rfl ha hb he
    (independent_base_square hp hv)

theorem common_group_countable_defect [Countable F] [Countable ι] [IsRealClosed F]
    (X Y : ι → PencilMatrix F) (h : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hfib : ∀ y, (Ioo (-(2 * ε)) (2 * ε) ∩ h ⁻¹' {y}).Countable)
    (hlist : ∀ a b : ℝ, |a| < ε → |b| < ε →
      ∃ i, realizesPencil (X i) (Y i) (h a) (h b) (h (b + a))) :
    ∃ (B : CommonPencilBase X Y h ε) (T : CommonPencilCoordinates B),
      (∀ z, (T.parameter ⁻¹' {z}).Countable) ∧
      (∃ C : Set (PGL(2, ℝ)), C.Countable ∧
        ∀ t : B.domain, ∃ p ∈ C, T.parameter t = p • (h t : OnePoint ℝ)) ∧
      (B.coefficientSubgroup : Set B.rightGroup).Countable ∧
      ∀ a : B.domain, (a : ℝ) ∉ B.exceptions → ∃ N : Set ℝ, N.Countable ∧
        ∀ (b : B.domain) (hc : (a : ℝ) + b ∈ B.domain), (b : ℝ) ∉ N →
          T.value ⟨(a : ℝ) + b, hc⟩ * (T.value a)⁻¹ * (T.value b)⁻¹ ∈ B.coefficientSubgroup := by
  obtain ⟨B⟩ := exists_common_generic_pencil_base X Y h hε hfib hlist
  obtain ⟨T⟩ := common_pencil_coordinates B
  have hsub : B.domain ⊆ Ioo (-(2 * ε)) (2 * ε) := fun t ht ↦
    ⟨by linarith [ht.1, B.radius_lt], by linarith [ht.2, B.radius_lt]⟩
  have hf (y : ℝ) : (B.domain ∩ h ⁻¹' {y}).Countable :=
    (hfib y).mono (inter_subset_inter_left (h ⁻¹' {y}) hsub)
  exact ⟨B, T, T.countable_fibers hf, T.countable_charts, B.coefficientSubgroup_countable,
    T.generic_defect hf hlist⟩

theorem common_group_countable_defect_on_interval [Countable F] [Countable ι] [IsRealClosed F]
    (X Y : ι → PencilMatrix F) {I : Set ℝ} (h : I → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hI : Ioo (-(2 * ε)) (2 * ε) ⊆ I) (hfib : ∀ y : ℝ, (h ⁻¹' {y}).Countable)
    (hlist : ∀ (a b : I), |(a : ℝ)| < ε → |(b : ℝ)| < ε → ∀ hab : (b : ℝ) + (a : ℝ) ∈ I,
      ∃ i, realizesPencil (X i) (Y i) (h a) (h b) (h ⟨(b : ℝ) + (a : ℝ), hab⟩)) :
    ∃ (B : CommonPencilBase X Y (extendPencilTrace h) ε) (T : CommonPencilCoordinates B)
      (hV : B.domain ⊆ I),
      (∀ z, (T.parameter ⁻¹' {z}).Countable) ∧
      (∃ C : Set (PGL(2, ℝ)), C.Countable ∧
        ∀ t : B.domain, ∃ p ∈ C, T.parameter t = p • (h ⟨t, hV t.2⟩ : OnePoint ℝ)) ∧
      (B.coefficientSubgroup : Set B.rightGroup).Countable ∧
      ∀ a : B.domain, (a : ℝ) ∉ B.exceptions → ∃ N : Set ℝ, N.Countable ∧
        ∀ (b : B.domain) (hc : (a : ℝ) + b ∈ B.domain), (b : ℝ) ∉ N →
          T.value ⟨(a : ℝ) + b, hc⟩ * (T.value a)⁻¹ * (T.value b)⁻¹ ∈ B.coefficientSubgroup := by
  have hf (y : ℝ) : (Ioo (-(2 * ε)) (2 * ε) ∩ extendPencilTrace h ⁻¹' {y}).Countable := by
    apply ((hfib y).image Subtype.val).mono
    intro t ht
    exact ⟨⟨t, hI ht.1⟩, (extendPencilTrace_of_mem h (hI ht.1)).symm.trans ht.2, rfl⟩
  have hl (a b : ℝ) (ha : |a| < ε) (hb : |b| < ε) :
      ∃ i, realizesPencil (X i) (Y i) (extendPencilTrace h a) (extendPencilTrace h b)
        (extendPencilTrace h (b + a)) := by
    obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hb
    have haI : a ∈ I := hI ⟨by linarith, by linarith⟩
    have hbI : b ∈ I := hI ⟨by linarith, by linarith⟩
    have habI : b + a ∈ I := hI ⟨by linarith, by linarith⟩
    simpa only [extendPencilTrace_of_mem h haI, extendPencilTrace_of_mem h hbI,
      extendPencilTrace_of_mem h habI] using hlist ⟨a, haI⟩ ⟨b, hbI⟩ ha hb habI
  obtain ⟨B, T, hT, ⟨C, hC, hcover⟩, hK, hrow⟩ :=
    common_group_countable_defect X Y (extendPencilTrace h) hε hf hl
  have hV : B.domain ⊆ I := fun t ht ↦
    hI ⟨by linarith [ht.1, B.radius_lt], by linarith [ht.2, B.radius_lt]⟩
  refine ⟨B, T, hV, hT, ⟨C, hC, fun t ↦ ?_⟩, hK, hrow⟩
  simpa only [extendPencilTrace_of_mem h (hV t.2)] using hcover t

end LowDimensionalTopology.Geometry.GeodesicRigidity
