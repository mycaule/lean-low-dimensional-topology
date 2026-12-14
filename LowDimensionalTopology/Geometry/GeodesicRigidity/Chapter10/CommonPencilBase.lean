module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.PencilRealizations
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

public section
noncomputable section

open Set
open scoped Polynomial MatrixGroups IntermediateField.algebraAdjoinAdjoin

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F : Type*} [Field F] [Algebra F ℝ] {ι : Type*}

theorem countable_generic_field [Countable F] {n : Type*} [Countable n] {x : n → ℝ}
    (hi : AlgebraicIndependent F x) : Countable (IntermediateField.adjoin F (range x)) := by
  let R := MvPolynomial n F
  let : Countable R := (MvPolynomial.basisMonomials n F).repr.injective.countable
  let : Countable (FractionRing R) :=
    (IsLocalization.mk'_surjective (S := FractionRing R) (nonZeroDivisors R)).countable
  exact hi.aevalEquivField.symm.injective.countable

theorem countable_preimage_on {h : ℝ → ℝ} {V I : Set ℝ} (hV : V ⊆ I)
    (hfib : ∀ y, (I ∩ h ⁻¹' {y}).Countable) {C : Set ℝ} (hc : C.Countable) :
    (V ∩ h ⁻¹' C).Countable := by
  let : Countable C := hc.to_subtype
  apply (Set.countable_iUnion fun y : C ↦ hfib y).mono
  intro t ht
  exact mem_iUnion.mpr ⟨⟨h t, ht.2⟩, hV ht.1, rfl⟩

private theorem exists_in_interval_outside {d : ℝ} (hd : 0 < d) {C : Set ℝ} (hC : C.Countable) :
    ∃ x ∈ Ioo (-d) d, x ∉ C := by
  apply Set.not_subset.mp
  intro hs
  have h := Cardinal.Real.Ioo_countable_iff.mp (hC.mono hs)
  linarith

private theorem countable_constant_rows [Countable ι] (X Y : ι → PencilMatrix F)
    (h : ℝ → ℝ) (x : ℝ) {V I : Set ℝ} (hV : ∀ t ∈ V, x + t ∈ I)
    (hfib : ∀ y, (I ∩ h ⁻¹' {y}).Countable) :
    (⋃ i, {t | t ∈ V ∧ ¬ LinearIndependent F ![X i, Y i] ∧
      realizesPencil (X i) (Y i) (h t) (h x) (h (x + t))}).Countable := by
  apply Set.countable_iUnion
  intro i
  let T := {t | t ∈ V ∧ ¬ LinearIndependent F ![X i, Y i] ∧
    realizesPencil (X i) (Y i) (h t) (h x) (h (x + t))}
  change T.Countable
  rcases eq_empty_or_nonempty T with he | ⟨t₀, ht₀⟩
  · rw [he]
    exact Set.countable_empty
  · have hmaps : MapsTo (x + ·) T (I ∩ h ⁻¹' {h (x + t₀)}) := by
      intro t ht
      exact ⟨hV t ht.1, dependent_pencil_realizations_equal ht.2.1 ht.2.2 ht₀.2.2⟩
    exact hmaps.countable_of_injOn (fun _ _ _ _ he ↦ add_left_cancel he) (hfib _)

theorem independent_pair {w u : ℝ} (hw : AlgebraicIndependent F ![w])
    (hu : Transcendental (IntermediateField.adjoin F (range ![w])) u) :
    AlgebraicIndependent F ![w, u] := by
  let p : Fin 2 → Option (Fin 1) := ![some 0, none]
  have hp : Function.Injective p := by decide
  have he : (fun o : Option (Fin 1) ↦ o.elim u ![w]) ∘ p = ![w, u] := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact ((hw.option_iff_transcendental u).mpr
    (IntermediateField.transcendental_adjoin_iff.mp hu)).comp p hp

theorem independent_base_square {w u v : ℝ} (hp : AlgebraicIndependent F ![w, u])
    (hv : Transcendental (IntermediateField.adjoin F (range ![w, u])) v) :
    AlgebraicIndependent F (fun o : Option (Fin 2) ↦ o.elim w ![u, v]) := by
  let perm (o : Option (Fin 2)) : Option (Fin 2) := o.elim (some 0) ![some 1, none]
  have hinj : Function.Injective perm := by decide
  have he : (fun o : Option (Fin 2) ↦ o.elim v ![w, u]) ∘ perm =
      (fun o : Option (Fin 2) ↦ o.elim w ![u, v]) := by
    funext o
    cases o with
    | none => rfl
    | some i => fin_cases i <;> rfl
  rw [← he]
  exact ((hp.option_iff_transcendental v).mpr
    (IntermediateField.transcendental_adjoin_iff.mp hv)).comp perm hinj

private theorem independent_base_pair {w u v : ℝ}
    (hi : AlgebraicIndependent F (fun o : Option (Fin 2) ↦ o.elim w ![u, v])) :
    AlgebraicIndependent F (fun o : Option (Fin 1) ↦ o.elim w ![v]) := by
  let p : Option (Fin 1) → Option (Fin 2) := Option.map fun _ ↦ 1
  have hp : Function.Injective p := by decide
  have he : (fun o : Option (Fin 2) ↦ o.elim w ![u, v]) ∘ p =
      (fun o : Option (Fin 1) ↦ o.elim w ![v]) := by
    funext o
    cases o with
    | none => rfl
    | some i =>
      fin_cases i
      rfl
  rw [← he]
  exact hi.comp p hp

structure CommonPencilBase (X Y : ι → PencilMatrix F) (h : ℝ → ℝ) (ε : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < ε / 10
  x₀ : ℝ
  x₀_mem : x₀ ∈ Ioo (-radius) radius
  base_transcendental : Transcendental F (h x₀)
  a₀ : ℝ
  a₀_mem : a₀ ∈ Ioo (-radius) radius
  anchor_transcendental : Transcendental (IntermediateField.adjoin F (range ![h x₀])) (h a₀)
  coefficient_field_countable : Countable (IntermediateField.adjoin F (range ![h x₀, h a₀]))
  anchor : ι
  anchor_realizes : realizesPencil (X anchor) (Y anchor) (h a₀) (h x₀) (h (x₀ + a₀))
  anchor_independent : LinearIndependent F ![X anchor, Y anchor]
  exceptions : Set ℝ
  exceptions_countable : exceptions.Countable
  exceptions_subset : exceptions ⊆ Ioo (-radius) radius
  good : ∀ t ∈ Ioo (-radius) radius, t ∉ exceptions →
    Transcendental (IntermediateField.adjoin F (range ![h x₀, h a₀])) (h t) ∧
    (∃ i, realizesPencil (X i) (Y i) (h t) (h x₀) (h (x₀ + t))) ∧
    ∀ i, realizesPencil (X i) (Y i) (h t) (h x₀) (h (x₀ + t)) →
      LinearIndependent F ![X i, Y i] ∧
      Submodule.span F {1, basePencilGenerator (X anchor) (Y anchor)} =
        Submodule.span F {1, basePencilGenerator (X i) (Y i)} ∧
      realPencilRightGroup (X anchor) (Y anchor) = realPencilRightGroup (X i) (Y i) ∧
      ∀ j, realizesPencil (X j) (Y j) (h t) (h x₀) (h (x₀ + t)) →
        SameRationalPencil (X i) (Y i) (X j) (Y j)

theorem exists_common_generic_pencil_base [CharZero F] [Countable F] [Countable ι]
    (X Y : ι → PencilMatrix F) (h : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hfib : ∀ y : ℝ, (Ioo (-(2 * ε)) (2 * ε) ∩ h ⁻¹' {y}).Countable)
    (hlist : ∀ a b : ℝ, |a| < ε → |b| < ε →
      ∃ i, realizesPencil (X i) (Y i) (h a) (h b) (h (b + a))) :
    Nonempty (CommonPencilBase X Y h ε) := by
  classical
  let δ := ε / 20
  let V := Ioo (-δ) δ
  let I := Ioo (-(2 * ε)) (2 * ε)
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ < ε / 10 := by dsimp [δ]; linarith
  have hV : V ⊆ I := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have small (t : ℝ) (ht : t ∈ V) : |t| < ε := abs_lt.mpr
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have smallSum (a : ℝ) (ha : a ∈ V) (b : ℝ) (hb : b ∈ V) : |a + b| < ε := abs_lt.mpr
    ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  obtain ⟨x₀, hx₀, hxAlg⟩ := exists_in_interval_outside hd
    (countable_preimage_on hV hfib (Algebraic.countable F ℝ))
  have hw : Transcendental F (h x₀) := fun hc ↦ hxAlg ⟨hx₀, hc⟩
  have hwi : AlgebraicIndependent F ![h x₀] := algebraicIndependent_iff_transcendental.mpr hw
  let K₁ := IntermediateField.adjoin F (range ![h x₀])
  let : Countable K₁ := countable_generic_field hwi
  let bad := ⋃ i, {t | t ∈ V ∧ ¬ LinearIndependent F ![X i, Y i] ∧
    realizesPencil (X i) (Y i) (h t) (h x₀) (h (x₀ + t))}
  have hbad : bad.Countable := countable_constant_rows X Y h x₀ (I := I)
    (fun t ht ↦ let hs := abs_lt.mp (smallSum x₀ hx₀ t ht)
                ⟨by linarith [hs.1], by linarith [hs.2]⟩) hfib
  have hind {a : ℝ} (ha : a ∈ V) (hn : a ∉ bad) {i : ι}
      (hi : realizesPencil (X i) (Y i) (h a) (h x₀) (h (x₀ + a))) :
      LinearIndependent F ![X i, Y i] := by
    by_contra hc
    exact hn (mem_iUnion.mpr ⟨i, ha, hc, hi⟩)
  obtain ⟨a₀, ha₀, havoid⟩ := exists_in_interval_outside hd
    (hbad.union (countable_preimage_on hV hfib (Algebraic.countable K₁ ℝ)))
  have hu : Transcendental K₁ (h a₀) := fun hc ↦ havoid (Or.inr ⟨ha₀, hc⟩)
  have habad : a₀ ∉ bad := fun hmem ↦ havoid (Or.inl hmem)
  have hui := independent_pair hwi hu
  let K₂ := IntermediateField.adjoin F (range ![h x₀, h a₀])
  let : Countable K₂ := countable_generic_field hui
  let E := bad ∪ (V ∩ h ⁻¹' {v : ℝ | IsAlgebraic K₂ v})
  have hE : E.Countable := hbad.union (countable_preimage_on hV hfib (Algebraic.countable K₂ ℝ))
  have hEV : E ⊆ V := by
    intro t ht
    rcases ht with ht | ht
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      exact hi.1
    · exact ht.1
  obtain ⟨k, hk⟩ := hlist a₀ x₀ (small a₀ ha₀) (small x₀ hx₀)
  have hik := hind ha₀ habad hk
  refine ⟨⟨δ, hd, hd', x₀, hx₀, hw, a₀, ha₀, hu, ‹Countable K₂›, k, hk, hik, E, hE, hEV, ?_⟩⟩
  intro t ht hn
  have hv : Transcendental K₂ (h t) := fun hc ↦ hn (Or.inr ⟨ht, hc⟩)
  have htbad : t ∉ bad := fun hb ↦ hn (Or.inl hb)
  have hi := independent_base_square hui hv
  refine ⟨hv, hlist t x₀ (small t ht) (small x₀ hx₀), fun i hBi ↦ ?_⟩
  obtain ⟨l, hL⟩ := hlist t (x₀ + a₀) (small t ht) (smallSum x₀ hx₀ a₀ ha₀)
  obtain ⟨m, hR⟩ := hlist a₀ (x₀ + t) (small a₀ ha₀) (smallSum x₀ hx₀ t ht)
  have hR' : realizesPencil (X m) (Y m) (h a₀) (h (x₀ + t)) (h ((x₀ + a₀) + t)) := by
    simpa only [add_right_comm x₀ t a₀] using hR
  have hsquare := rational_square_of_four_realizations _ _ _ _ _ _ _ _ hi hk hBi hL hR'
  have hij := hind ht htbad hBi
  have hh := right_groups_in_a_square (RingHom.id F) (algebraMap F ℝ)
    (X k) (Y k) (X i) (Y i) (affinePencilPolynomial (X l) (Y l))
    (affinePencilPolynomial (X m) (Y m)) hik hij hL.det_ne_zero hR'.det_ne_zero
    (by simpa only [RingHom.mapMatrix_id, RingHom.id_apply] using hsquare)
    (pencilBase_regular hk.det_ne_zero) (pencilBase_regular hBi.det_ne_zero)
  exact ⟨hij, hh.2.1, hh.2.2, fun j hj ↦
    same_pencil_of_generic_realizations (independent_base_pair hi) hBi hj⟩

noncomputable def extendPencilTrace {I : Set ℝ} (h : I → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ I then h ⟨t, ht⟩ else 0

theorem extendPencilTrace_of_mem {I : Set ℝ} (h : I → ℝ) {t : ℝ} (ht : t ∈ I) :
    extendPencilTrace h t = h ⟨t, ht⟩ := dite_eq_left ht

theorem common_generic_pencil_base_on_interval [CharZero F] [Countable F] [Countable ι]
    (X Y : ι → PencilMatrix F) {I : Set ℝ} (h : I → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hI : Ioo (-(2 * ε)) (2 * ε) ⊆ I) (hfib : ∀ y : ℝ, (h ⁻¹' {y}).Countable)
    (hlist : ∀ (a b : I), |(a : ℝ)| < ε → |(b : ℝ)| < ε → ∀ hab : (b : ℝ) + (a : ℝ) ∈ I,
      ∃ i, realizesPencil (X i) (Y i) (h a) (h b) (h ⟨(b : ℝ) + (a : ℝ), hab⟩)) :
    Nonempty (CommonPencilBase X Y (extendPencilTrace h) ε) := by
  apply exists_common_generic_pencil_base X Y (extendPencilTrace h) hε
  · intro y
    apply ((hfib y).image Subtype.val).mono
    intro t ht
    exact ⟨⟨t, hI ht.1⟩, (extendPencilTrace_of_mem h (hI ht.1)).symm.trans ht.2, rfl⟩
  · intro a b ha hb
    obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hb
    have haI : a ∈ I := hI ⟨by linarith, by linarith⟩
    have hbI : b ∈ I := hI ⟨by linarith, by linarith⟩
    have habI : b + a ∈ I := hI ⟨by linarith, by linarith⟩
    simpa only [extendPencilTrace_of_mem h haI, extendPencilTrace_of_mem h hbI,
      extendPencilTrace_of_mem h habI] using hlist ⟨a, haI⟩ ⟨b, hbI⟩ ha hb habI

end LowDimensionalTopology.Geometry.GeodesicRigidity
