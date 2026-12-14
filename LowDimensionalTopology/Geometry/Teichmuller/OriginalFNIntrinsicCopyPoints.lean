/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPositiveNormalizerSide

/-! The two prescribed copies in an arbitrary original FN realization
give exactly the two actual intrinsic frontier points over any given
global cuff point. The component and cuff indices are recovered from the
actual whole frontier census, including distinct copies in one self-glued
component. No incidence or fibre-count certificate is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}

/-- The actual intrinsic frontier index of a point in a given pants. -/
def OriginalFNIntrinsicPants.frontierCuffIndex
    {C : Set X} {global : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C global) (y : frontier P.kernel) : Fin 3 :=
  (mem_iUnion.mp (P.frontier_eq_iUnion_cuff.le y.property)).choose

theorem OriginalFNIntrinsicPants.frontierCuffIndex_mem
    {C : Set X} {global : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C global) (y : frontier P.kernel) :
    y.val ∈ range (P.cuff (P.frontierCuffIndex y)).curve :=
  (mem_iUnion.mp (P.frontier_eq_iUnion_cuff.le y.property)).choose_spec

theorem OriginalFNIntrinsicPants.frontierCuffIndex_eq
    {C : Set X} {global : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C global) (y : frontier P.kernel)
    (i : Fin 3) (hy : y.val ∈ range (P.cuff i).curve) : P.frontierCuffIndex y = i :=
  P.cuff_index_eq_of_common_point (P.frontierCuffIndex_mem y) hy

/-- All actual intrinsic frontier points over the specified global point,
with the original component indices and original chosen extensions. -/
def originalFNCuffIntrinsicFiber (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) (x : range (D.cuff j).curve) : Type :=
  Σ a : Fin (2 * g - 2),
    {y : frontier (D.pants a).kernel // (D.pants a).projection y.val = x.val}

/-- The specified intrinsic copy supplies its actual unique cuff point
over the given original global point by the given cuff homeomorphism. -/
def OriginalFNRealization.copyPointOver
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (c : Fin 2) : originalFNCuffIntrinsicFiber D j x := by
  let a := inc.copy (j, c)
  let P := D.pants a.1
  have hj : (inc.copy.symm (a.1, a.2)).1 = j :=
    congrArg Prod.fst (inc.copy.symm_apply_apply (j, c))
  let x' : range (D.cuff (inc.copy.symm (a.1, a.2)).1).curve := ⟨x.val, hj.symm ▸ x.property⟩
  let y := (P.cuffMap a.2).symm x'
  have hy : y.val ∈ frontier P.kernel := by
    rw [P.frontier_eq_iUnion_cuff]
    exact mem_iUnion.mpr ⟨a.2, y.property⟩
  have hproj : P.projection y.val = x.val :=
    (P.cuffMap_val a.2 y).symm.trans
      (congrArg Subtype.val ((P.cuffMap a.2).apply_symm_apply x'))
  exact ⟨a.1, ⟨⟨y.val, hy⟩, hproj⟩⟩

theorem OriginalFNRealization.copyPointOver_index
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) (c : Fin 2) :
    ((D.copyPointOver j x c).1,
      (D.pants (D.copyPointOver j x c).1).frontierCuffIndex (D.copyPointOver j x c).2.val) =
        inc.copy (j, c) := by
  apply Prod.ext
  · rfl
  · apply (D.pants (inc.copy (j, c)).1).frontierCuffIndex_eq
    exact ((D.pants (inc.copy (j, c)).1).cuffMap (inc.copy (j, c)).2).symm
      ⟨x.val, by simpa only [Prod.eta, Equiv.symm_apply_apply] using x.property⟩ |>.property

theorem OriginalFNRealization.copyPointOver_injective
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) : Function.Injective (D.copyPointOver j x) := by
  intro c d h
  have hi := congrArg (fun y : originalFNCuffIntrinsicFiber D j x =>
    (y.1, (D.pants y.1).frontierCuffIndex y.2.val)) h
  rw [D.copyPointOver_index, D.copyPointOver_index] at hi
  exact congrArg Prod.snd (inc.copy.injective hi)

set_option maxHeartbeats 800000 in
/-- Every actual intrinsic frontier point over this global cuff point
belongs to exactly one of the two prescribed copies of that same cuff. -/
theorem OriginalFNRealization.copyPointOver_surjective
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) : Function.Surjective (D.copyPointOver j x) := by
  rintro ⟨a, y⟩
  let P := D.pants a
  let i := P.frontierCuffIndex y.val
  have hyi : y.val.val ∈ range (P.cuff i).curve := P.frontierCuffIndex_mem y.val
  have hxi : x.val ∈ range (D.cuff (inc.copy.symm (a, i)).1).curve := by
    have hm := (P.projection_cuff_image i).le (mem_image_of_mem P.projection hyi)
    change (D.pants a).projection y.val.val ∈ range (D.cuff (inc.copy.symm (a, i)).1).curve at hm
    rw [y.property] at hm
    exact hm
  have hindex : (inc.copy.symm (a, i)).1 = j := by
    by_contra hn
    have hdis := D.decomposing.1.2 (mem_range_self (inc.copy.symm (a, i)).1)
      (mem_range_self j) (fun h => hn (D.distinct h))
    exact disjoint_left.mp hdis hxi x.property
  let c := (inc.copy.symm (a, i)).2
  have hlabel : inc.copy (j, c) = (a, i) := by
    have hp : (j, c) = inc.copy.symm (a, i) := Prod.ext hindex.symm rfl
    rw [hp, inc.copy.apply_symm_apply]
  refine ⟨c, ?_⟩
  generalize hz : D.copyPointOver j x c = z
  have hzi := D.copyPointOver_index j x c
  rw [hz, hlabel] at hzi
  rcases z with ⟨b, z⟩
  have hba : b = a := congrArg Prod.fst hzi
  cases hba
  have hzindex : (D.pants a).frontierCuffIndex z.val = i := congrArg Prod.snd hzi
  have hzmem : z.val.val ∈ range ((D.pants a).cuff i).curve := by
    rw [← hzindex]
    exact (D.pants a).frontierCuffIndex_mem z.val
  have hpoints : z.val.val = y.val.val := (D.pants a).projection_injOn_cuff i hzmem hyi
    (z.property.trans y.property.symm)
  have heq : z = y := Subtype.ext (Subtype.ext hpoints)
  cases heq
  rfl

/-- The two literal prescribed copies are equivalent to the entire
actual intrinsic frontier fibre over any given global cuff point. -/
def OriginalFNRealization.copyPointOverEquiv
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) : Fin 2 ≃ originalFNCuffIntrinsicFiber D j x :=
  Equiv.ofBijective (D.copyPointOver j x)
    ⟨D.copyPointOver_injective j x, D.copyPointOver_surjective j x⟩

theorem OriginalFNRealization.intrinsicCuffFiber_card_eq_two
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (x : range (D.cuff j).curve) : Nat.card (originalFNCuffIntrinsicFiber D j x) = 2 := by
  rw [← Nat.card_congr (D.copyPointOverEquiv j x)]
  exact Nat.card_fin 2

end LowDimensionalTopology.Geometry.Teichmuller
