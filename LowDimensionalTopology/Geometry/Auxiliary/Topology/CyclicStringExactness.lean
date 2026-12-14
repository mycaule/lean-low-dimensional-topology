module

public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CyclicStringOperators
public import Mathlib.RepresentationTheory.Homological.FiniteCyclic

/-! Exactness of cyclic difference and norm on the actual free based-string modules. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Auxiliary
open Finsupp

@[simp] theorem cyclicLabelTranslate_zero {n p : ℕ} (v : CyclicLabel n p) :
    cyclicLabelTranslate 0 v = v := by simp [cyclicLabelTranslate]

@[simp] theorem cyclicStringTranslate_zero {n p : ℕ} (v : CyclicString n p) :
    cyclicStringTranslate 0 v = v := by
  have hh : cyclicLabelTranslate (n := n) (p := p) 0 = id := funext cyclicLabelTranslate_zero
  simp only [cyclicStringTranslate, cyclicLabelTranslate_zero, hh, List.map_id]

theorem cyclicLabelTranslate_add {n p : ℕ} (a b : ZMod p) (v : CyclicLabel n p) :
    cyclicLabelTranslate a (cyclicLabelTranslate b v) = cyclicLabelTranslate (a + b) v := by
  change (v.1, (v.2 + b) + a) = (v.1, v.2 + (a + b))
  rw [add_assoc, add_comm b a]

theorem cyclicStringTranslate_add {n p : ℕ} (a b : ZMod p) (v : CyclicString n p) :
    cyclicStringTranslate a (cyclicStringTranslate b v) = cyclicStringTranslate (a + b) v := by
  simp only [cyclicStringTranslate, cyclicLabelTranslate_add, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact cyclicLabelTranslate_add a b x

@[simp] theorem cyclicStringAction_zero (n p : ℕ) : cyclicStringAction n p 0 = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro v r
  simp

theorem cyclicStringAction_add {n p : ℕ} (a b : ZMod p) :
    (cyclicStringAction n p a).comp (cyclicStringAction n p b) = cyclicStringAction n p (a + b) := by
  apply Finsupp.lhom_ext
  intro v r
  simp only [LinearMap.comp_apply, cyclicStringAction_single, cyclicStringTranslate_add]

theorem cyclicStringTranslate_injective {n p : ℕ} (a : ZMod p) :
    Function.Injective (cyclicStringTranslate (n := n) a) := by
  apply Function.LeftInverse.injective (g := cyclicStringTranslate (-a))
  intro v
  rw [cyclicStringTranslate_add, neg_add_cancel, cyclicStringTranslate_zero]

theorem cyclicStringAction_apply {n p : ℕ} (a : ZMod p) (x : CyclicStringChains n p)
    (v : CyclicString n p) : cyclicStringAction n p a x v = x (cyclicStringTranslate (-a) v) := by
  have hh := Finsupp.mapDomain_apply_of_injective (cyclicStringTranslate_injective a)
    x (cyclicStringTranslate (-a) v)
  change Finsupp.mapDomain (cyclicStringTranslate a) x v = _
  simpa only [cyclicStringTranslate_add, add_neg_cancel, cyclicStringTranslate_zero] using hh

theorem cyclicStringNorm_apply {n p : ℕ} [NeZero p] (x : CyclicStringChains n p)
    (v : CyclicString n p) :
    cyclicStringNorm n p x v = ∑ a : ZMod p, x (cyclicStringTranslate (-a) v) := by
  simp [cyclicStringNorm, cyclicStringAction_apply]

def cyclicStringZeroSlice (n p : ℕ) :
    CyclicStringChains n p →ₗ[ZMod p] CyclicStringChains n p := by
  classical
  exact
    { Finsupp.filterAddHom (fun v : CyclicString n p => v.1.2 = 0) with
      map_smul' := fun c x => by
        ext v
        change ((c • x).filter (fun v => v.1.2 = 0)) v =
          (c • x.filter (fun v => v.1.2 = 0)) v
        simp only [Finsupp.filter_apply, Finsupp.smul_apply]
        split_ifs <;> simp }

theorem cyclicStringZeroSlice_apply {n p : ℕ} (x : CyclicStringChains n p) (v : CyclicString n p) :
    cyclicStringZeroSlice n p x v = if v.1.2 = 0 then x v else 0 := by
  classical
  rfl

def cyclicStringNormalize {n p : ℕ} (v : CyclicString n p) : CyclicString n p :=
  cyclicStringTranslate (-v.1.2) v

def cyclicStringOrbitSum (n p : ℕ) :
    CyclicStringChains n p →ₗ[ZMod p] CyclicStringChains n p :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) cyclicStringNormalize

theorem cyclicStringZeroSlice_comp_norm (n p : ℕ) [NeZero p] :
    (cyclicStringZeroSlice n p).comp (cyclicStringNorm n p) = cyclicStringOrbitSum n p := by
  classical
  apply Finsupp.lhom_ext
  intro v r
  simp only [LinearMap.comp_apply, cyclicStringNorm, LinearMap.sum_apply, map_sum,
    cyclicStringAction_single]
  have hphase (a : ZMod p) : (cyclicStringTranslate a v).1.2 = 0 ↔ a = -v.1.2 := by
    change v.1.2 + a = 0 ↔ a = -v.1.2
    exact ⟨eq_neg_of_add_eq_zero_right, fun ha => by rw [ha, add_neg_cancel]⟩
  have hfilter (a : ZMod p) :
      cyclicStringZeroSlice n p (Finsupp.single (cyclicStringTranslate a v) r) =
        if a = -v.1.2 then Finsupp.single (cyclicStringTranslate a v) r else 0 := by
    change (Finsupp.single (cyclicStringTranslate a v) r).filter _ = _
    by_cases ha : a = -v.1.2
    · rw [ite_eq_left ha]
      exact Finsupp.filter_single_of_pos (fun v : CyclicString n p => v.1.2 = 0) ((hphase a).mpr ha)
    · rw [ite_eq_right ha]
      exact Finsupp.filter_single_of_neg (fun v : CyclicString n p => v.1.2 = 0)
        (fun hh => ha ((hphase a).mp hh))
  simp only [hfilter]
  simp [cyclicStringOrbitSum, cyclicStringNormalize]

theorem cyclicStringNorm_zeroSlice_apply {n p : ℕ} [NeZero p]
    (x : CyclicStringChains n p) (v : CyclicString n p) :
    cyclicStringNorm n p (cyclicStringZeroSlice n p x) v = x (cyclicStringNormalize v) := by
  classical
  rw [cyclicStringNorm_apply]
  simp only [cyclicStringZeroSlice_apply]
  have hphase (a : ZMod p) : (cyclicStringTranslate (-a) v).1.2 = 0 ↔ a = v.1.2 := by
    change v.1.2 + -a = 0 ↔ a = v.1.2
    rw [← sub_eq_add_neg, sub_eq_zero, eq_comm]
  simp only [hphase]
  simp [cyclicStringNormalize]

theorem cyclicStringAction_comp_norm {n p : ℕ} [NeZero p] (a : ZMod p) :
    (cyclicStringAction n p a).comp (cyclicStringNorm n p) = cyclicStringNorm n p := by
  classical
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, cyclicStringNorm, LinearMap.sum_apply, map_sum]
  have hh (b : ZMod p) : cyclicStringAction n p a (cyclicStringAction n p b x) =
      cyclicStringAction n p (a + b) x := DFunLike.congr_fun (cyclicStringAction_add a b) x
  simp only [hh]
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)

theorem cyclicStringNorm_comp_action {n p : ℕ} [NeZero p] (a : ZMod p) :
    (cyclicStringNorm n p).comp (cyclicStringAction n p a) = cyclicStringNorm n p := by
  classical
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, cyclicStringNorm, LinearMap.sum_apply]
  have hh (b : ZMod p) : cyclicStringAction n p b (cyclicStringAction n p a x) =
      cyclicStringAction n p (b + a) x := DFunLike.congr_fun (cyclicStringAction_add b a) x
  simp only [hh]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem cyclicString_invariant_of_delta_zero {n p : ℕ} [NeZero p]
    {x : CyclicStringChains n p} (hx : cyclicStringDelta n p x = 0) (a : ZMod p) :
    cyclicStringAction n p a x = x := by
  have hone : cyclicStringAction n p 1 x = x := by
    change cyclicStringAction n p 1 x - x = 0 at hx
    exact sub_eq_zero.mp hx
  have hn (j : ℕ) : cyclicStringAction n p (j : ZMod p) x = x := by
    induction j with
    | zero => rw [Nat.cast_zero, cyclicStringAction_zero]; rfl
    | succ j ih =>
      rw [Nat.cast_succ, ← cyclicStringAction_add]
      change cyclicStringAction n p (j : ZMod p) (cyclicStringAction n p 1 x) = x
      rw [hone, ih]
  simpa only [ZMod.natCast_zmod_val] using hn a.val

/-- Cyclic invariants are exactly norms on the actual based-string module. -/
theorem cyclicString_ker_delta (n p : ℕ) [NeZero p] :
    LinearMap.ker (cyclicStringDelta n p) = LinearMap.range (cyclicStringNorm n p) := by
  classical
  ext x
  constructor
  · intro hx
    refine ⟨cyclicStringZeroSlice n p x, ?_⟩
    ext v
    rw [cyclicStringNorm_zeroSlice_apply]
    have hh := congrArg (fun z : CyclicStringChains n p => z v)
      (cyclicString_invariant_of_delta_zero (LinearMap.mem_ker.mp hx) v.1.2)
    rw [cyclicStringAction_apply] at hh
    exact hh
  · rintro ⟨y, rfl⟩
    change cyclicStringAction n p 1 (cyclicStringNorm n p y) - cyclicStringNorm n p y = 0
    have hh := DFunLike.congr_fun (cyclicStringAction_comp_norm (n := n) (p := p) 1) y
    exact sub_eq_zero.mpr hh

def cyclicStringRepresentation (n p : ℕ) :
    Representation (ZMod p) (Multiplicative (ZMod p)) (CyclicStringChains n p) where
  toFun a := cyclicStringAction n p a.toAdd
  map_one' := cyclicStringAction_zero n p
  map_mul' a b := (cyclicStringAction_add a.toAdd b.toAdd).symm

theorem cyclicString_generator (p : ℕ) [NeZero p] :
    ∀ a : Multiplicative (ZMod p), a ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod p)) := by
  let : Fintype (Multiplicative (ZMod p)) := Fintype.ofEquiv _ Multiplicative.ofAdd
  intro a
  apply mem_powers_iff_mem_zpowers.mp
  refine ⟨a.toAdd.val, ?_⟩
  apply Multiplicative.toAdd.injective
  change (a.toAdd.val : ℕ) • (1 : ZMod p) = a.toAdd
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem cyclicString_sub_orbitSum_mem_coinvariants {n p : ℕ} (x : CyclicStringChains n p) :
    x - cyclicStringOrbitSum n p x ∈ Representation.Coinvariants.ker (cyclicStringRepresentation n p) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hx hy
  | single v r =>
    have hh := Representation.Coinvariants.sub_mem_ker (ρ := cyclicStringRepresentation n p)
      (Multiplicative.ofAdd (-v.1.2)) (Finsupp.single v r)
    have hn := neg_mem hh
    change -(cyclicStringAction n p (-v.1.2) (Finsupp.single v r) - Finsupp.single v r) ∈
      Representation.Coinvariants.ker (cyclicStringRepresentation n p) at hn
    have hn' : Finsupp.single v r - cyclicStringAction n p (-v.1.2) (Finsupp.single v r) ∈
        Representation.Coinvariants.ker (cyclicStringRepresentation n p) := by
      simpa only [neg_sub] using hn
    rw [cyclicStringAction_single] at hn'
    have hOrbit : cyclicStringOrbitSum n p (Finsupp.single v r) =
        Finsupp.single (cyclicStringNormalize v) r := by simp [cyclicStringOrbitSum]
    rw [hOrbit]
    exact hn'

/-- Zero norm is exactly a cyclic difference, including all string lengths. -/
theorem cyclicString_ker_norm (n p : ℕ) [NeZero p] :
    LinearMap.ker (cyclicStringNorm n p) = LinearMap.range (cyclicStringDelta n p) := by
  classical
  let : Fintype (Multiplicative (ZMod p)) := Fintype.ofEquiv _ Multiplicative.ofAdd
  ext x
  constructor
  · intro hx
    have hzero : cyclicStringOrbitSum n p x = 0 := by
      rw [← cyclicStringZeroSlice_comp_norm]
      change cyclicStringZeroSlice n p (cyclicStringNorm n p x) = 0
      rw [LinearMap.mem_ker.mp hx, map_zero]
    have hh := cyclicString_sub_orbitSum_mem_coinvariants x
    rw [hzero, sub_zero] at hh
    rw [Representation.FiniteCyclicGroup.coinvariantsKer_eq_range
      (cyclicStringRepresentation n p) (Multiplicative.ofAdd (1 : ZMod p))
      (cyclicString_generator p)] at hh
    exact hh
  · rintro ⟨y, rfl⟩
    change cyclicStringNorm n p (cyclicStringAction n p 1 y - y) = 0
    rw [map_sub]
    have hh := DFunLike.congr_fun (cyclicStringNorm_comp_action (n := n) (p := p) 1) y
    exact sub_eq_zero.mpr hh

theorem cyclicStringOp_exact (n p : ℕ) [NeZero p] (e : ZMod 2) :
    LinearMap.ker (cyclicStringOp n p e) = LinearMap.range (cyclicStringOp n p (e + 1)) := by
  classical
  have hzero : cyclicStringOp n p 0 = cyclicStringDelta n p := by
    unfold cyclicStringOp
    split_ifs <;> first | rfl | contradiction
  have hone : cyclicStringOp n p 1 = cyclicStringNorm n p := by
    unfold cyclicStringOp
    split_ifs with hh
    · exact False.elim (one_ne_zero hh)
    · rfl
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) e with rfl | rfl
  · rw [show (0 : ZMod 2) + 1 = 1 by decide, hzero, hone]
    exact cyclicString_ker_delta n p
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, hone, hzero]
    exact cyclicString_ker_norm n p

end LowDimensionalTopology.Geometry.Auxiliary
