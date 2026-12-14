/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Literal quotient-cover monodromy under change of basepoint

The projection of a genuine path in the actual covering space transports
monodromy without changing its value in the same deck group. Arbitrary base
paths give conjugate values: choose a real covering-space path, then apply
Tau Ceti's already-proved independence of basepoint transport on conjugacy
classes. Neither a chosen conjugator nor a loop's holonomy is an input.

The reused Tau Ceti basepoint-change proofs retain their original authors and
Apache 2.0 license in the vendored dependency.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped unitInterval

namespace IsQuotientCoveringMap
variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)

/-- Along the projection of a genuine path in the actual covering space,
basepoint transport preserves the same literal deck-group monodromy. -/
theorem fundamentalGroupToMulOpposite_basechange_native_path
    {a b : E} (Γ : Path a b) (l : FundamentalGroup X (p b)) :
    hp.fundamentalGroupToMulOpposite ⟨a, rfl⟩
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath (Γ.map hp.continuous)).symm l) =
        hp.fundamentalGroupToMulOpposite ⟨b, rfl⟩ l := by
  rw [hp.fundamentalGroupToMulOpposite_apply_eq_iff,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  let c := hp.isCoveringMap
  let q := Path.Homotopic.Quotient.mk (Γ.map hp.continuous)
  change (hp.fundamentalGroupToMulOpposite ⟨b, rfl⟩ l).unop • a =
    (c.monodromy (q.trans (l.asHom.trans q.symm)) ⟨a, rfl⟩).val
  rw [c.monodromy_trans_apply, c.monodromy_trans_apply]
  have hq : c.monodromy q ⟨a, rfl⟩ = ⟨b, rfl⟩ := c.monodromy_map (.mk Γ)
  have hqs : c.monodromy q.symm ⟨b, rfl⟩ = ⟨a, rfl⟩ := by
    have hs := c.monodromy_map (Path.Homotopic.Quotient.mk Γ.symm)
    change c.monodromy (Path.Homotopic.Quotient.mk (Γ.symm.map hp.continuous)) ⟨b, rfl⟩ = ⟨a, rfl⟩ at hs
    exact hs
  have hm : c.monodromy l.asHom ⟨b, rfl⟩ =
      hp.toPermFiber (p b) (hp.fundamentalGroupToMulOpposite ⟨b, rfl⟩ l).unop ⟨b, rfl⟩ :=
    Subtype.ext (hp.unop_fundamentalGroupToMulOpposite_smul (e := ⟨b, rfl⟩) (γ := l)).symm
  rw [hq, hm, hp.monodromy_toPermFiber, hqs]
  rfl

/-- For an arbitrary actual path in the base, change of basepoint gives a
conjugate literal monodromy in the same original deck group. No chosen
conjugator or lifted-loop holonomy is an extra hypothesis. -/
theorem fundamentalGroupToMulOpposite_basechange_isConj [PathConnectedSpace E]
    (a b : E) (α : Path (p a) (p b)) (l : FundamentalGroup X (p b)) :
    IsConj
      (hp.fundamentalGroupToMulOpposite ⟨a, rfl⟩
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm l))
      (hp.fundamentalGroupToMulOpposite ⟨b, rfl⟩ l) := by
  let Γ := PathConnectedSpace.somePath a b
  let β := Γ.map hp.continuous
  have hc : IsConj
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm l)
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath β).symm l) := by
    apply ConjClasses.mk_eq_mk_iff_isConj.mp
    have he := congrArg (fun e => e.symm (ConjClasses.mk l))
      (FundamentalGroup.conjClassesEquivOfPath_eq α β)
    simpa only [FundamentalGroup.conjClassesEquivOfPath_symm_mk] using he
  have hh := (hp.fundamentalGroupToMulOpposite ⟨a, rfl⟩).map_isConj hc
  rw [hp.fundamentalGroupToMulOpposite_basechange_native_path Γ l] at hh
  exact hh

end IsQuotientCoveringMap
