/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularPairQuotientReflection
public import Mathlib.GroupTheory.OrderOfElement
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularThreeMirrorOpenGap
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Group

/-!
# Finite-order elements of the original annular mirror group

A shortest mirror word among conjugates in the same subgroup has no equal
adjacent letters. If it has at least two letters, its first and last letters
also differ. The existing annular ping-pong regions then show that all its
positive powers move a point of the gap into the first mirror region. Thus
a nonidentity element of finite order is conjugate to a single original mirror.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem annularMirrorWord_maps
    (σ : Fin 3 → (ℍ ≃ᵢ ℍ)) (A : Fin 3 → Set ℍ)
    (hcross : Pairwise fun i j => MapsTo (σ i) (A j) (A i))
    (i : Fin 3) (l : List (Fin 3))
    (hchain : (i :: l).IsChain (· ≠ ·)) (V : Set ℍ)
    (hlast : ∀ j ∈ (i :: l).getLast?, MapsTo (σ j) V (A j)) :
    MapsTo ((List.map σ (i :: l)).prod) V (A i) := by
  induction l generalizing i with
  | nil => simpa using hlast i (by simp)
  | cons j l ih =>
      have htail : MapsTo ((List.map σ (j :: l)).prod) V (A j) :=
        ih j (List.isChain_cons_cons.mp hchain).2
          (fun k hk => hlast k (by simpa only [List.getLast?_cons_cons] using hk))
      intro z hz
      change σ i (((List.map σ (j :: l)).prod) z) ∈ A i
      exact hcross (List.isChain_cons_cons.mp hchain).1 (htail hz)

/-- Every nonidentity finite-order element of the actual full annular
mirror group is conjugate inside that group to an original mirror. -/
theorem annularReflectionTorsion (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
    (hin : 1 + r < x) (hout : x + r < E) :
    let S := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
    let σ : Fin 3 → (ℍ ≃ᵢ ℍ) := fun i => halfPlaneLineReflectionIsometry (S i)
    let H : Subgroup (ℍ ≃ᵢ ℍ) := ⨆ i : Fin 3, Subgroup.zpowers (σ i)
    ∀ h ∈ H, h ≠ 1 → IsOfFinOrder h →
      ∃ k ∈ H, ∃ i : Fin 3, h = k * σ i * k⁻¹ := by
  classical
  let S := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
  let σ : Fin 3 → (ℍ ≃ᵢ ℍ) := fun i => halfPlaneLineReflectionIsometry (S i)
  let H : Subgroup (ℍ ≃ᵢ ℍ) := ⨆ i : Fin 3, Subgroup.zpowers (σ i)
  let A : Fin 3 → Set ℍ :=
    ![{z : ℍ | ‖(z : ℂ)‖ < 1}, {z : ℍ | E < ‖(z : ℂ)‖},
      {z : ℍ | ‖(z : ℂ) - (x : ℂ)‖ < r}]
  let U := {z : ℍ | 1 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < E ∧
    r < ‖(z : ℂ) - (x : ℂ)‖}
  have hσvec : σ =
      ![halfPlaneLineReflectionIsometry (HalfPlaneLine.circle 0 1 zero_lt_one),
        halfPlaneLineReflectionIsometry (HalfPlaneLine.circle 0 E (zero_lt_one.trans hE)),
        halfPlaneLineReflectionIsometry (HalfPlaneLine.circle x r hr)] := by
    funext i
    fin_cases i <;> rfl
  have hgeom : (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      IsOpen U ∧ U.Nonempty ∧ (Pairwise fun i j => σ i '' A j ⊆ A i) ∧
      (∀ i, σ i '' U ⊆ A i) ∧ (∀ i, Disjoint (A i) U) := by
    rw [hσvec]
    exact annular_three_mirror_open_gap E r x hE hr hin hout
  obtain ⟨_, _, ⟨z, hz⟩, hcross', hstart', hgap⟩ := hgeom
  have hcross : Pairwise fun i j => MapsTo (σ i) (A j) (A i) :=
    fun i j hij w hw => hcross' hij (mem_image_of_mem _ hw)
  have hstart (i : Fin 3) : MapsTo (σ i) U (A i) :=
    fun w hw => hstart' i (mem_image_of_mem _ hw)
  have hσ (i : Fin 3) : σ i ∈ H :=
    (le_iSup (fun j => Subgroup.zpowers (σ j)) i) (Subgroup.mem_zpowers _)
  have hsq (i : Fin 3) : σ i * σ i = 1 := by
    simpa only [pow_two] using nativeLineReflection_square (S i)
  have hinv (i : Fin 3) : (σ i)⁻¹ = σ i := inv_eq_of_mul_eq_one_left (hsq i)
  have hH : H = Subgroup.closure (range σ) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (mem_range_self i))
    · apply (Subgroup.closure_le _).mpr
      rintro w ⟨i, rfl⟩
      exact hσ i
  have hwords : ∀ h ∈ H, ∃ l : List (Fin 3), (l.map σ).prod = h := by
    intro h hh
    rw [hH] at hh
    induction hh using Subgroup.closure_induction with
    | mem h hh =>
        obtain ⟨i, rfl⟩ := hh
        exact ⟨[i], by simp⟩
    | one => exact ⟨[], rfl⟩
    | mul a b _ _ ha hb =>
        obtain ⟨l, hl⟩ := ha
        obtain ⟨m, hm⟩ := hb
        exact ⟨l ++ m, by simp only [List.map_append, List.prod_append, hl, hm]⟩
    | inv a _ ha =>
        obtain ⟨l, hl⟩ := ha
        refine ⟨l.reverse, ?_⟩
        rw [List.map_reverse, List.prod_reverse_noncomm]
        simpa only [List.map_map, Function.comp_def, hinv] using congrArg Inv.inv hl
  change ∀ h ∈ H, h ≠ 1 → IsOfFinOrder h → ∃ k ∈ H, ∃ i, h = k * σ i * k⁻¹
  intro h hh hne hfin
  let P : ℕ → Prop := fun n => ∃ k ∈ H, ∃ l : List (Fin 3),
    l.length = n ∧ (l.map σ).prod = k * h * k⁻¹
  have hex : ∃ n, P n := by
    obtain ⟨l, hl⟩ := hwords h hh
    refine ⟨l.length, 1, H.one_mem, l, rfl, ?_⟩
    simpa using hl
  obtain ⟨k, hk, l, hlen, hrep⟩ := Nat.find_spec hex
  have hmin (k' : ℍ ≃ᵢ ℍ) (hk' : k' ∈ H) (m : List (Fin 3))
      (hm : (m.map σ).prod = k' * h * k'⁻¹) : l.length ≤ m.length := by
    rw [hlen]
    exact Nat.find_min' hex ⟨k', hk', m, rfl, hm⟩
  have hwordne : (l.map σ).prod ≠ 1 := by
    intro he
    have hc : k * h * k⁻¹ = 1 := hrep.symm.trans he
    apply hne
    calc
      h = k⁻¹ * (k * h * k⁻¹) * k := by group
      _ = 1 := by rw [hc]; group
  have hwordfin : IsOfFinOrder (l.map σ).prod := by
    rw [hrep]
    exact (MulAut.conj k).toMonoidHom.isOfFinOrder hfin
  have hchain : l.IsChain (· ≠ ·) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro i j l₁ l₂ hl hij
    subst j
    have hshort : ((l₁ ++ l₂).map σ).prod = (l.map σ).prod := by
      rw [hl]
      simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      rw [← mul_assoc (σ i) (σ i), hsq, one_mul]
    have hm := hmin k hk (l₁ ++ l₂) (hshort.trans hrep)
    rw [hl] at hm
    simp only [List.length_append, List.length_cons] at hm
    omega
  cases l with
  | nil => exact (hwordne rfl).elim
  | cons i l =>
      cases l with
      | nil =>
          refine ⟨k⁻¹, H.inv_mem hk, i, ?_⟩
          have he : σ i = k * h * k⁻¹ := by simpa using hrep
          rw [he]
          group
      | cons j l =>
          have hend : ∀ a ∈ (i :: j :: l).getLast?, a ≠ i := by
            intro a ha hai
            subst a
            have he : (j :: l).dropLast ++ [i] = j :: l :=
              List.dropLast_append_getLast? i (by
                simpa only [List.getLast?_cons_cons] using ha)
            have hvalue : ((i :: j :: l).map σ).prod =
                σ i * (((j :: l).dropLast.map σ).prod) * (σ i)⁻¹ := by
              conv_lhs => rw [← he]
              simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append,
                List.map_nil, List.prod_nil, mul_one, hinv, mul_assoc]
            have hshort : (((j :: l).dropLast.map σ).prod) =
                ((σ i)⁻¹ * k) * h * ((σ i)⁻¹ * k)⁻¹ := by
              calc
                (((j :: l).dropLast.map σ).prod) =
                    (σ i)⁻¹ * (((i :: j :: l).map σ).prod) * σ i := by
                  rw [hvalue]
                  group
                _ = ((σ i)⁻¹ * k) * h * ((σ i)⁻¹ * k)⁻¹ := by
                  rw [hrep]
                  group
            have hm := hmin ((σ i)⁻¹ * k) (H.mul_mem (H.inv_mem (hσ i)) hk)
              (j :: l).dropLast hshort
            have hlength := congrArg List.length he
            simp only [List.length_cons, List.length_append] at hm hlength
            omega
          have hfirst : MapsTo (((i :: j :: l).map σ).prod) U (A i) :=
            annularMirrorWord_maps σ A hcross i (j :: l) hchain U
              (fun a _ => hstart a)
          have hcycle : MapsTo (((i :: j :: l).map σ).prod) (A i) (A i) :=
            annularMirrorWord_maps σ A hcross i (j :: l) hchain (A i)
              (fun a ha => hcross (hend a ha))
          have hpowers (n : ℕ) : (((i :: j :: l).map σ).prod ^ (n + 1)) z ∈ A i := by
            induction n with
            | zero => simpa using hfirst hz
            | succ n ih =>
                rw [pow_succ']
                exact hcycle ih
          obtain ⟨n, hn, hp⟩ := hwordfin.exists_pow_eq_one
          cases n with
          | zero => omega
          | succ n =>
              have hzA := hpowers n
              rw [hp] at hzA
              exact (disjoint_left.mp (hgap i) hzA hz).elim

end LowDimensionalTopology.Geometry.Hyperbolic
