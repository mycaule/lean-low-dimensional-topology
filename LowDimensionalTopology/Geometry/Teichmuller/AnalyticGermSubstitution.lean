/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermAction
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermFiniteQuotient

/-! Substitution of analytic coordinate germs and the zero-dimensional base case. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {z : E} {w : F}

def germOf {f : E → ℂ} (hf : AnalyticAt ℂ f z) : analyticGerms z :=
  ⟨Germ.coeRingHom (𝓝 z) f, Subring.mem_map.mpr ⟨f, hf, rfl⟩⟩

theorem analyticGerms_rep (a : analyticGerms z) :
    ∃ f : E → ℂ, ∃ hf : AnalyticAt ℂ f z, germOf hf = a := by
  obtain ⟨f, hf, he⟩ := Subring.mem_map.mp a.property
  exact ⟨f, hf, Subtype.ext he⟩

def germSubstitution {u : E → F} (hu : AnalyticAt ℂ u z) (he : u z = w) :
    analyticGerms w →+* analyticGerms z :=
  ((pullHom u (show Tendsto u (𝓝 z) (𝓝 w) from he ▸ hu.continuousAt.tendsto)).comp
    (analyticGerms w).subtype).codRestrict (analyticGerms z) (by
      rintro ⟨x, hx⟩
      obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp hx
      change AnalyticAt ℂ f w at hf
      exact Subring.mem_map.mpr ⟨f ∘ u, hf.comp_of_eq hu he, rfl⟩)

theorem germSubstitution_germOf {u : E → F} (hu : AnalyticAt ℂ u z) (he : u z = w)
    {f : F → ℂ} (hf : AnalyticAt ℂ f w) :
    germSubstitution hu he (germOf hf) = germOf (hf.comp_of_eq hu he) := rfl

def germOfConst (z : E) : ℂ →+* analyticGerms z where
  toFun c := germOf (f := fun _ => c) analyticAt_const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem noetherian_zero_dimensional [Subsingleton E] (z : E) :
    IsNoetherianRing (analyticGerms z) := by
  apply isNoetherianRing_of_surjective ℂ _ (germOfConst z)
  intro a
  obtain ⟨f, hf, rfl⟩ := analyticGerms_rep a
  refine ⟨f z, Subtype.ext (Germ.coe_eq.mpr ?_)⟩
  exact Eventually.of_forall fun y => congrArg f (Subsingleton.elim z y)

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
