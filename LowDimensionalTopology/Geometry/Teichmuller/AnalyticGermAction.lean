/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticQuotientGermRing

public import Mathlib.Algebra.Algebra.Subalgebra.Operations

/-! Analytic germs in an open vector-space chart and pullback by a group fixing the center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Group H]


/-- Actual germs with an analytic representative at the indicated point. -/
def analyticGerms (z : E) : Subring (Germ (𝓝 z) ℂ) :=
  (show Subring (E → ℂ) from
    { carrier := {f | AnalyticAt ℂ f z}
      zero_mem' := analyticAt_const
      one_mem' := analyticAt_const
      add_mem' := fun hf hg => hf.add hg
      neg_mem' := fun hf => hf.neg
      mul_mem' := fun hf hg => hf.mul hg }).map (Germ.coeRingHom (𝓝 z))

instance (z : E) : IsDomain (analyticGerms z) := by
  unfold analyticGerms
  exact isDomain_of_pullback (P := id) (z := z) Filter.map_id fun _ hf => hf

def pullHom {X Y : Type*} {l : Filter X} {k : Filter Y} (f : X → Y) (hf : Tendsto f l k) :
    Germ k ℂ →+* Germ l ℂ where
  toFun a := a.compTendsto f hf
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := Germ.inductionOn₂ a b fun _ _ => rfl
  map_mul' a b := Germ.inductionOn₂ a b fun _ _ => rfl

variable (F : H →* Equiv.Perm E) (z : E)
    (hp : ∀ h : H, F h z = z) (ha : ∀ h : H, AnalyticAt ℂ (F h) z)

include hp ha in
theorem analytic_tendsto (h : H) : Tendsto (F h) (𝓝 z) (𝓝 z) := by
  simpa only [hp h] using (ha h).continuousAt.tendsto

def pullActionHom (h : H) : analyticGerms z →+* analyticGerms z :=
  ((pullHom (F h⁻¹) (analytic_tendsto F z hp ha h⁻¹)).comp
    (analyticGerms z).subtype).codRestrict (analyticGerms z) (by
      rintro ⟨x, hx⟩
      obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp hx
      change AnalyticAt ℂ f z at hf
      exact Subring.mem_map.mpr ⟨f ∘ F h⁻¹, AnalyticAt.comp
        (show AnalyticAt ℂ f (F h⁻¹ z) by rw [hp]; exact hf) (ha h⁻¹), rfl⟩)

@[instance_reducible] def germAction : MulSemiringAction H (analyticGerms z) where
  smul := fun h => pullActionHom F z hp ha h
  smul_one h := map_one (pullActionHom F z hp ha h)
  smul_zero h := map_zero (pullActionHom F z hp ha h)
  smul_add h := map_add (pullActionHom F z hp ha h)
  smul_mul h := map_mul (pullActionHom F z hp ha h)
  one_smul := by
    rintro ⟨x, hx⟩
    obtain ⟨f, _, rfl⟩ := Subring.mem_map.mp hx
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun y => congrArg f (by simp)
  mul_smul := by
    rintro g h ⟨x, hx⟩
    obtain ⟨f, _, rfl⟩ := Subring.mem_map.mp hx
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun y => congrArg f (by simp)

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
