module

public import LowDimensionalTopology.Geometry.Auxiliary.Topology.FiniteClosedCyclicLabeling
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.PrimeCyclicSortedTuple
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

/-! Finite equivariant labels for a free prime action in finite real coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped BigOperators

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

universe u
variable {X : Type u} [TopologicalSpace X] {p k : ℕ} [Fact p.Prime]

private def orbitPoint (f : X ≃ₜ X) (x : X) (a : ZMod p) : X := (f ^ a.val) x

private theorem orbitPoint_shift (f : X ≃ₜ X) (hfp : f ^ p = 1) (x : X) (a : ZMod p) :
    orbitPoint f (f x) a = orbitPoint f x (a + 1) := by
  have hone : (1 : ZMod p).val = 1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  have hmod : f ^ ((a.val + 1) % p) = f ^ (a.val + 1) :=
    pow_eq_pow_of_modEq (Nat.mod_modEq (a.val + 1) p) hfp
  unfold orbitPoint
  rw [ZMod.val_add, hone, hmod, pow_succ, Homeomorph.mul_apply]

private theorem orbitPoint_zero (f : X ≃ₜ X) (x : X) : orbitPoint f x (0 : ZMod p) = x := by
  simp only [orbitPoint, ZMod.val_zero, pow_zero, Homeomorph.one_apply]

private theorem orbitPoint_one (f : X ≃ₜ X) (x : X) : orbitPoint f x (1 : ZMod p) = f x := by
  rw [orbitPoint, ZMod.val_one'' (Fact.out : p.Prime).ne_one, pow_one]

private def coordinateEnergy (e : X → Fin k → ℝ) (f : X ≃ₜ X) (x : X) (j : Fin k) : ℝ :=
  ∑ a : ZMod p, ∑ b : ZMod p, (e (orbitPoint f x a) j - e (orbitPoint f x b) j) ^ 2

private theorem coordinateEnergy_nonneg (e : X → Fin k → ℝ) (f : X ≃ₜ X) (x : X) (j : Fin k) :
    0 ≤ coordinateEnergy (p := p) e f x j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem coordinateEnergy_term (e : X → Fin k → ℝ) (f : X ≃ₜ X)
    (x : X) (j : Fin k) (a b : ZMod p) :
    (e (orbitPoint f x a) j - e (orbitPoint f x b) j) ^ 2 ≤ coordinateEnergy (p := p) e f x j := by
  have hinner : (e (orbitPoint f x a) j - e (orbitPoint f x b) j) ^ 2 ≤
      ∑ c : ZMod p, (e (orbitPoint f x a) j - e (orbitPoint f x c) j) ^ 2 :=
    Finset.single_le_sum (fun c _ => sq_nonneg (e (orbitPoint f x a) j - e (orbitPoint f x c) j))
      (Finset.mem_univ b)
  have houter : (∑ c : ZMod p, (e (orbitPoint f x a) j - e (orbitPoint f x c) j) ^ 2) ≤
      coordinateEnergy (p := p) e f x j :=
    Finset.single_le_sum (fun d _ => Finset.sum_nonneg fun c _ =>
      sq_nonneg (e (orbitPoint f x d) j - e (orbitPoint f x c) j)) (Finset.mem_univ a)
  exact hinner.trans houter


private theorem coordinateEnergy_continuous (e : X → Fin k → ℝ) (he : Continuous e)
    (f : X ≃ₜ X) (j : Fin k) : Continuous (fun x => coordinateEnergy (p := p) e f x j) := by
  unfold coordinateEnergy orbitPoint
  fun_prop

private theorem cyclic_energy_add (v : ZMod p → ℝ) (d : ZMod p) :
    (∑ a : ZMod p, ∑ b : ZMod p, (v (a + d) - v (b + d)) ^ 2) =
      ∑ a : ZMod p, ∑ b : ZMod p, (v a - v b) ^ 2 := by
  calc
    _ = ∑ a : ZMod p, ∑ b : ZMod p, (v (a + d) - v b) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      exact Equiv.sum_comp (Equiv.addRight d) (fun b => (v (a + d) - v b) ^ 2)
    _ = _ := Equiv.sum_comp (Equiv.addRight d) (fun a => ∑ b : ZMod p, (v a - v b) ^ 2)

private theorem coordinateEnergy_shift (e : X → Fin k → ℝ) (f : X ≃ₜ X)
    (hfp : f ^ p = 1) (x : X) (j : Fin k) :
    coordinateEnergy (p := p) e f (f x) j = coordinateEnergy (p := p) e f x j := by
  unfold coordinateEnergy
  simp only [orbitPoint_shift f hfp]
  exact cyclic_energy_add (fun a : ZMod p => e (orbitPoint f x a) j) 1


private def coordinateSlice (e : X → Fin k → ℝ) (f : X ≃ₜ X)
    (i : Fin k × Equiv.Perm (Fin p)) (a : ZMod p) : Set X :=
  {x | Monotone (fun r : Fin p => e (orbitPoint f x ((ZMod.finEquiv p) (i.2 r) - a)) i.1) ∧
    ∀ j : Fin k, coordinateEnergy (p := p) e f x j ≤ coordinateEnergy (p := p) e f x i.1}

private theorem coordinateSlice_closed (e : X → Fin k → ℝ) (he : Continuous e)
    (f : X ≃ₜ X) (i : Fin k × Equiv.Perm (Fin p)) (a : ZMod p) :
    IsClosed (coordinateSlice e f i a) := by
  have hm : IsClosed {x : X | Monotone (fun r : Fin p =>
      e (orbitPoint f x ((ZMod.finEquiv p) (i.2 r) - a)) i.1)} := by
    apply isClosed_monotone.preimage
    apply continuous_pi
    intro r
    exact (continuous_apply i.1).comp (he.comp (f ^ ((ZMod.finEquiv p) (i.2 r) - a).val).continuous)
  have hd : IsClosed {x : X | ∀ j : Fin k,
      coordinateEnergy (p := p) e f x j ≤ coordinateEnergy (p := p) e f x i.1} := by
    convert isClosed_iInter (fun j : Fin k => isClosed_le
      (coordinateEnergy_continuous (p := p) e he f j) (coordinateEnergy_continuous (p := p) e he f i.1)) using 1
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
  exact hm.inter hd

private theorem coordinateSlice_cover (e : X → Fin k → ℝ) (hinj : Function.Injective e)
    (f : X ≃ₜ X) (hfree : ∀ x : X, f x ≠ x) (x : X) :
    ∃ (i : Fin k × Equiv.Perm (Fin p)) (a : ZMod p), x ∈ coordinateSlice e f i a := by
  classical
  have hne : e (f x) ≠ e x := fun h => hfree x (hinj h)
  obtain ⟨j₀, _⟩ := Function.ne_iff.mp hne
  let : Nonempty (Fin k) := ⟨j₀⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (coordinateEnergy (p := p) e f x) Finset.univ_nonempty
  let v : Fin p → ℝ := fun r => e (orbitPoint f x ((ZMod.finEquiv p) r)) j
  refine ⟨(j, Tuple.sort v), 0, ?_, fun l => hj l (Finset.mem_univ _)⟩
  simp only [sub_zero]
  exact Tuple.monotone_sort v

private theorem coordinateSlice_disjoint (e : X → Fin k → ℝ) (hinj : Function.Injective e)
    (f : X ≃ₜ X) (hfree : ∀ x : X, f x ≠ x)
    (i : Fin k × Equiv.Perm (Fin p)) (a b : ZMod p) (hab : a ≠ b) :
    Disjoint (coordinateSlice e f i a) (coordinateSlice e f i b) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  have hconst := prime_cyclic_sorted_tuple_constant
    (fun r => e (orbitPoint f x r) i.1) i.2 a b hab hxa.1 hxb.1
  have hzero : coordinateEnergy (p := p) e f x i.1 = 0 := by
    unfold coordinateEnergy
    simp only [hconst, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
  apply hfree x
  apply hinj
  funext j
  have hterm := coordinateEnergy_term e f x j (1 : ZMod p) 0
  rw [orbitPoint_one, orbitPoint_zero] at hterm
  have hj := hxa.2 j
  rw [hzero] at hj
  nlinarith [coordinateEnergy_nonneg (p := p) e f x j]

private theorem coordinateSlice_shift (e : X → Fin k → ℝ) (f : X ≃ₜ X)
    (hfp : f ^ p = 1) (i : Fin k × Equiv.Perm (Fin p)) (a : ZMod p) (x : X) :
    f x ∈ coordinateSlice e f i (a + 1) ↔ x ∈ coordinateSlice e f i a := by
  have he (r : Fin p) :
      e (orbitPoint f (f x) ((ZMod.finEquiv p) (i.2 r) - (a + 1))) i.1 =
        e (orbitPoint f x ((ZMod.finEquiv p) (i.2 r) - a)) i.1 := by
    rw [orbitPoint_shift f hfp]
    congr 2
    ring
  change (Monotone _ ∧ _) ↔ (Monotone _ ∧ _)
  simp only [he, coordinateEnergy_shift e f hfp]

/-- A continuous injection into finite real coordinates supplies finite
equivariant phase labels for every free prime-order action. -/
theorem exists_finite_equivariant_labels_of_continuous_injective
    (e : X → Fin k → ℝ) (he : Continuous e) (hinj : Function.Injective e)
    (f : X ≃ₜ X) (hfp : f ^ p = 1) (hfree : ∀ x : X, f x ≠ x) :
    ∃ (n : ℕ) (L : X → Fin n × ZMod p),
      (∀ x, L (f x) = ((L x).1, (L x).2 + 1)) ∧
      ∀ x, ∀ᶠ z : X × X in 𝓝 (x, x),
        (L z.1).1 = (L z.2).1 → L z.1 = L z.2 := by
  classical
  let C := Fin k × Equiv.Perm (Fin p)
  let E : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let S (i : Fin (Fintype.card C)) (a : ZMod p) := coordinateSlice e f (E.symm i) a
  obtain ⟨L, hL⟩ := finite_closed_cyclic_slices_labeling f S
    (fun i a => coordinateSlice_closed e he f (E.symm i) a)
    (fun i a b hab => coordinateSlice_disjoint e hinj f hfree (E.symm i) a b hab)
    (fun x => by
      obtain ⟨i, a, hi⟩ := coordinateSlice_cover (p := p) e hinj f hfree x
      exact ⟨E i, a, by simpa only [S, E.symm_apply_apply] using hi⟩)
    (fun i a x => coordinateSlice_shift e f hfp (E.symm i) a x)
  exact ⟨Fintype.card C, L, hL⟩

end LowDimensionalTopology.Geometry.Auxiliary.Topology
