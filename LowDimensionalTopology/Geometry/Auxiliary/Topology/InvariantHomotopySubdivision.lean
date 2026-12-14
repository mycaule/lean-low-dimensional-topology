module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum

/-! Finite simultaneous homotopy subdivisions for invariant diagonal neighborhoods. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

universe u v w

private theorem isOpen_forall_compact
    {A : Type u} {B : Type v} {C : Type w}
    [TopologicalSpace A] [TopologicalSpace B] [CompactSpace B] [TopologicalSpace C]
    (g : A × B → C) (hg : Continuous g) {V : Set C} (hV : IsOpen V) :
    IsOpen {a : A | ∀ b : B, g (a, b) ∈ V} := by
  have hb : IsClosed (g ⁻¹' Vᶜ) := hV.isClosed_compl.preimage hg
  have hi := isClosedMap_fst_of_compactSpace (g ⁻¹' Vᶜ) hb
  have he : {a : A | ∀ b : B, g (a, b) ∈ V} = (Prod.fst '' (g ⁻¹' Vᶜ))ᶜ := by
    ext a
    simp
  rw [he]
  exact hi.isOpen_compl

private theorem finiteOrder_invariant_open_relation
    {X : Type u} [TopologicalSpace X] (v : X → X → Prop)
    (hv : IsOpen {z : X × X | v z.1 z.2}) (hd : ∀ x, v x x)
    (f : X ≃ₜ X) (p : ℕ) (hp : 0 < p) (hfp : f ^ p = 1) :
    ∃ w : X → X → Prop,
      IsOpen {z : X × X | w z.1 z.2} ∧ (∀ x, w x x) ∧
      (∀ x y, w (f x) (f y) ↔ w x y) ∧ ∀ x y, w x y → v x y := by
  let w (x y : X) : Prop := ∀ j ∈ Finset.range p, v ((f ^ j) x) ((f ^ j) y)
  have hopen : IsOpen {z : X × X | w z.1 z.2} := by
    have he : {z : X × X | w z.1 z.2} =
        ⋂ j ∈ Finset.range p, (fun z : X × X => ((f ^ j) z.1, (f ^ j) z.2)) ⁻¹'
          {z : X × X | v z.1 z.2} := by ext z; simp [w]
    rw [he]
    exact isOpen_biInter_finset fun j _ => hv.preimage
      (((f ^ j).continuous.comp continuous_fst).prodMk ((f ^ j).continuous.comp continuous_snd))
  have hall (x y : X) : w x y ↔ ∀ j : ℕ, v ((f ^ j) x) ((f ^ j) y) := by
    constructor
    · intro h j
      have he : f ^ j = f ^ (j % p) := pow_eq_pow_of_modEq (Nat.mod_modEq j p).symm hfp
      rw [he]
      exact h _ (Finset.mem_range.mpr (Nat.mod_lt _ hp))
    · intro h j _
      exact h j
  have hmap (x y : X) (h : w x y) : w (f x) (f y) := by
    apply (hall _ _).mpr
    intro j
    simpa only [pow_succ, Homeomorph.mul_apply] using (hall x y).mp h (j + 1)
  have hmapPow (n : ℕ) (x y : X) (h : w x y) : w ((f ^ n) x) ((f ^ n) y) := by
    induction n with
    | zero => simpa only [pow_zero, Homeomorph.one_apply] using h
    | succ n ih =>
      simpa only [pow_succ', Homeomorph.mul_apply] using hmap _ _ ih
  refine ⟨w, hopen, fun x j _ => hd _, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have hh := hmapPow (p - 1) (f x) (f y) h
      have he (z : X) : (f ^ (p - 1)) (f z) = z := by
        rw [← Homeomorph.mul_apply, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp.ne'), hfp]
        rfl
      simpa only [he] using hh
    · exact hmap x y
  · intro x y h
    simpa only [pow_zero, Homeomorph.one_apply] using (hall x y).mp h 0

/-- A continuous family of paths admits one invariant open relation and
one common finite subdivision for every finite collection of starting points. -/
theorem exists_invariant_relation_homotopy_subdivision
    {X : Type u} [TopologicalSpace X] (u : X → X → Prop)
    (hu : ∀ x : X, {z : X × X | u z.1 z.2} ∈ 𝓝 (x, x))
    (H : C(X × I, X)) (f : X ≃ₜ X) (p : ℕ) (hp : 0 < p) (hfp : f ^ p = 1) :
    ∃ w : X → X → Prop,
      IsOpen {z : X × X | w z.1 z.2} ∧ (∀ x, w x x) ∧
      (∀ x y, w (f x) (f y) ↔ w x y) ∧
      ∀ s : Finset X, ∃ (m : ℕ) (t : ℕ → I), t 0 = 0 ∧ t m = 1 ∧
        ∀ i < m, ∀ x ∈ s, ∀ y ∈ s, w x y →
          ∀ a ∈ ({i, i + 1} : Finset ℕ), ∀ b ∈ ({i, i + 1} : Finset ℕ),
            u (H (x, t a)) (H (y, t b)) := by
  classical
  let V : Set (X × X) := interior {z : X × X | u z.1 z.2}
  have hV : IsOpen V := isOpen_interior
  have hdiag (x : X) : (x, x) ∈ V := mem_interior_iff_mem_nhds.mpr (hu x)
  let G : (X × X) × I → X × X := fun z => (H (z.1.1, z.2), H (z.1.2, z.2))
  have hG : Continuous G := by fun_prop
  let v (x y : X) : Prop := ∀ t : I, (H (x, t), H (y, t)) ∈ V
  have hv : IsOpen {z : X × X | v z.1 z.2} := isOpen_forall_compact G hG hV
  have hvd (x : X) : v x x := fun t => hdiag _
  obtain ⟨w, hw, hwd, hwinv, hwv⟩ := finiteOrder_invariant_open_relation v hv hvd f p hp hfp
  refine ⟨w, hw, hwd, hwinv, ?_⟩
  intro s
  let T : Set (I × I) := {z | ∀ x ∈ s, ∀ y ∈ s, w x y → (H (x, z.1), H (y, z.2)) ∈ V}
  have hT : IsOpen T := by
    have he : T = ⋂ x ∈ s, ⋂ y ∈ s,
        {z : I × I | w x y → (H (x, z.1), H (y, z.2)) ∈ V} := by ext z; simp [T]
    rw [he]
    refine isOpen_biInter_finset fun x _ => isOpen_biInter_finset fun y _ => ?_
    by_cases hxy : w x y
    · convert hV.preimage
        (show Continuous (fun z : I × I => (H (x, z.1), H (y, z.2))) by fun_prop) using 1
      ext z
      simp only [mem_ofPred_eq, mem_preimage, hxy, true_implies]
    · simpa only [hxy, false_implies, ofPred_true] using (isOpen_univ : IsOpen (univ : Set (I × I)))
  let D : Set (I × I) := range (fun t : I => (t, t))
  have hD : IsCompact D := isCompact_range (continuous_id.prodMk continuous_id)
  have hDT : D ⊆ T := by
    rintro _ ⟨t, rfl⟩ x _ y _ hxy
    exact hwv x y hxy t
  obtain ⟨δ, hδ, hδT⟩ := hD.exists_thickening_subset_open hT hDT
  have hnear {a b : I} (hab : dist a b < δ) : (a, b) ∈ T := by
    apply hδT
    apply mem_thickening_iff.mpr
    refine ⟨(a, a), ⟨a, rfl⟩, ?_⟩
    simpa [Prod.dist_eq, dist_comm] using hab
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let m := n + 1
  have hm : 0 < (m : ℝ) := by dsimp only [m]; positivity
  let t (i : ℕ) : I := projIcc 0 1 zero_le_one ((i : ℝ) / m)
  have ht0 : t 0 = 0 := by simp only [t, Nat.cast_zero, zero_div, projIcc_left]; rfl
  have htm : t m = 1 := by simp only [t, div_self hm.ne', projIcc_right]; rfl
  refine ⟨m, t, ht0, htm, ?_⟩
  intro i _hi x hx y hy hxy a ha b hb
  have hab : |(a : ℝ) - b| ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  have hdist : dist (t a) (t b) < δ := by
    have hLip := (LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).dist_le_mul
      ((a : ℝ) / m) ((b : ℝ) / m)
    calc
      dist (t a) (t b) ≤ dist ((a : ℝ) / m) ((b : ℝ) / m) := by simpa only [NNReal.coe_one, one_mul] using hLip
      _ ≤ 1 / (m : ℝ) := by
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hm]
        exact div_le_div_of_nonneg_right hab hm.le
      _ < δ := by simpa only [m, Nat.cast_add, Nat.cast_one] using hn
  exact interior_subset (hnear hdist x hx y hy hxy)

end LowDimensionalTopology.Geometry.Auxiliary.Topology
