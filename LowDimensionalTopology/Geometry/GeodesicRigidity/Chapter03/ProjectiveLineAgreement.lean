/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.SuccPred.ENat

/-! # Agreement of projective-line transformations and their affine graphs -/

public section
noncomputable section

open Set
open scoped MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {K : Type*} [Field K] [DecidableEq K]

/-- A projectivity of the line is determined by its action on three distinct points. -/
theorem pgl_eq_of_agree_on_three {A B : PGL(2, K)} {x y z : OnePoint K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A • x = B • x) (hy : A • y = B • y) (hz : A • z = B • z) : A = B := by
  obtain ⟨g, h₀, h₁, hInf⟩ := (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hxy hxz hyz).exists
  have hB : Function.Injective (B • · : OnePoint K → OnePoint K) := MulAction.injective B
  have hcomp : A * g = B * g := by
    apply (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq (hB.ne hxy) (hB.ne hxz) (hB.ne hyz)).unique
    · simpa only [mul_smul, h₀, h₁, hInf] using
        (show A • x = B • x ∧ A • y = B • y ∧ A • z = B • z from ⟨hx, hy, hz⟩)
    · exact ⟨by rw [mul_smul, h₀], by rw [mul_smul, h₁], by rw [mul_smul, hInf]⟩
  exact mul_right_cancel hcomp

/-- The whole projective line, including infinity, has at most two agreement points for distinct
projectivities. -/
theorem encard_pgl_agreement_le_two {A B : PGL(2, K)} (hne : A ≠ B) :
    ({x : OnePoint K | A • x = B • x} : Set (OnePoint K)).encard ≤ 2 := by
  let s := {x : OnePoint K | A • x = B • x}
  change s.encard ≤ 2
  by_contra h
  have h₃ : (3 : ℕ∞) ≤ s.encard :=
    (ENat.natCast_add_one_le_iff (m := 2)).2 (lt_of_not_ge h)
  obtain ⟨p, hp, hi⟩ := (Set.le_encard_iff_exists_fin_injective s 3).1 h₃
  exact hne (pgl_eq_of_agree_on_three
    (hi.ne (by decide : (0 : Fin 3) ≠ 1))
    (hi.ne (by decide : (0 : Fin 3) ≠ 2))
    (hi.ne (by decide : (1 : Fin 3) ≠ 2)) (hp 0) (hp 1) (hp 2))

/-- The affine graph of a projectivity consists of the ordered pairs of finite coordinates
related by its projective action. -/
@[expose] def pglAffineGraph (A : PGL(2, K)) : Set (K × K) :=
  {p | A • (p.1 : OnePoint K) = (p.2 : OnePoint K)}

/-- The affine graphs of two distinct real or complex Möbius transformations meet in at most
two points. This is the Möbius case of `lem:mobius-finite` over a field. -/
theorem encard_inter_pglAffineGraph_le_two {A B : PGL(2, K)} (hne : A ≠ B) :
    (pglAffineGraph A ∩ pglAffineGraph B).encard ≤ 2 := by
  let first : K × K → OnePoint K := fun p => (p.1 : OnePoint K)
  have hmaps : MapsTo first (pglAffineGraph A ∩ pglAffineGraph B)
      {x : OnePoint K | A • x = B • x} := by
    intro p hp
    have hA : A • (p.1 : OnePoint K) = (p.2 : OnePoint K) := hp.1
    have hB : B • (p.1 : OnePoint K) = (p.2 : OnePoint K) := hp.2
    exact hA.trans hB.symm
  have hinj : InjOn first (pglAffineGraph A ∩ pglAffineGraph B) := by
    intro p hp q hq h
    have hfirst : p.1 = q.1 := OnePoint.coe_injective h
    have hpA : A • (p.1 : OnePoint K) = (p.2 : OnePoint K) := hp.1
    have hqA : A • (q.1 : OnePoint K) = (q.2 : OnePoint K) := hq.1
    apply Prod.ext hfirst
    apply OnePoint.coe_injective
    rw [← hpA, ← hqA, hfirst]
  exact (Set.encard_le_encard_of_injOn hmaps hinj).trans (encard_pgl_agreement_le_two hne)

/-- All points of agreement of a fixed projectivity with a countable list of other projectivities
form a countable subset of the projective line. -/
theorem countable_pgl_agreement_with_family {ι : Type*} [Countable ι]
    {A : PGL(2, K)} (B : ι → PGL(2, K)) (hne : ∀ i, A ≠ B i) :
    {x : OnePoint K | ∃ i, A • x = B i • x}.Countable := by
  have h : (⋃ i, {x : OnePoint K | A • x = B i • x}).Countable :=
    Set.countable_iUnion fun i =>
      (Set.finite_of_encard_le_coe (k := 2) (encard_pgl_agreement_le_two (hne i))).countable
  refine h.mono ?_
  rintro x ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- Uncountably many points of an affine graph can lie in a countable union of projective branches
only if one branch is that projectivity. The covered set can be any subset of a graph. -/
theorem exists_eq_of_uncountable_pglAffineGraph_cover {ι : Type*} [Countable ι]
    {A : PGL(2, K)} (B : ι → PGL(2, K)) {s : Set (K × K)} (hs : ¬ s.Countable)
    (hA : s ⊆ pglAffineGraph A) (hcover : s ⊆ ⋃ i, pglAffineGraph (B i)) :
    ∃ i, A = B i := by
  by_contra h
  have hne (i : ι) : A ≠ B i := fun he => h ⟨i, he⟩
  have hcount : (⋃ i, pglAffineGraph A ∩ pglAffineGraph (B i)).Countable :=
    Set.countable_iUnion fun i =>
      (Set.finite_of_encard_le_coe (k := 2) (encard_inter_pglAffineGraph_le_two (hne i))).countable
  refine hs (hcount.mono ?_)
  intro p hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hp)
  exact Set.mem_iUnion.mpr ⟨i, hA hp, hi⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity
