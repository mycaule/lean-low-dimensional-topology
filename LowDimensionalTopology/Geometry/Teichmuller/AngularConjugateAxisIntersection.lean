/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AngularTwistAxisBarriers
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffLiftDisjointness

/-! An actual plane conjugacy transports every axis-crossing cuff to a set
meeting the genuine target axis, without assuming a boundary extension. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Pull the genuine target axis back to a connected invariant set and use
the original hyperbolic crossing theorem. -/
theorem conjugate_axis_intersects_image_stripClock
    (D E : Deck) (hD : realSLMobius D ≠ 1) (htD : 4 < (Matrix.trace D.val) ^ 2)
    (hE : realSLMobius E ≠ 1) (htE : 4 < (Matrix.trace E.val) ^ 2)
    (F : ℍ ≃ₜ ℍ) (hDE : ∀ z : ℍ, F (D • z) = E • F z)
    (γ : ℝ → ℍ) (haxis : range γ = (hHyperbolicAxis D hD htD).carrier)
    (A : Deck) (hx : γ 0 ∈ range (stripClock A)) (hne : range γ ≠ range (stripClock A)) :
    ((hHyperbolicAxis E hE htE).carrier ∩ (F '' range (stripClock A))).Nonempty := by
  let J := (hHyperbolicAxis E hE htE).carrier
  have hJ : IsConnected J := by
    obtain ⟨β, hβ, hβrange⟩ := (hHyperbolicAxis E hE htE).exists_isometric_param
    rw [show J = range β from hβrange.symm]
    exact isConnected_range hβ.continuous
  have hJinv (z : ℍ) : E • z ∈ J ↔ z ∈ J := by
    have he : (E • · : ℍ → ℍ) '' J = J := hHyperbolicAxis_invariant E hE htE
    constructor
    · intro hz
      obtain ⟨w, hw, hew⟩ := he.symm.subset hz
      exact MulAction.injective E hew ▸ hw
    · exact fun hz => he.subset (mem_image_of_mem (E • · : ℍ → ℍ) hz)
  let K := F.symm '' J
  have hK : IsConnected K := hJ.image F.symm F.symm.continuous.continuousOn
  have hKmem (z : ℍ) : z ∈ K ↔ F z ∈ J := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [F.apply_symm_apply] using hw
    · exact fun hz => ⟨F z, hz, F.symm_apply_apply z⟩
  have hKinv (z : ℍ) : D • z ∈ K ↔ z ∈ K := by rw [hKmem, hKmem, hDE, hJinv]
  let L := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A)
  have hL : range (stripClock A) = L.carrier := translated_imaginaryAxisParam_range A
  have hLne : L ≠ hHyperbolicAxis D hD htD := by
    intro he
    exact hne (haxis.trans ((congrArg HalfPlaneLine.carrier he).symm.trans hL.symm))
  have hcross : (L.carrier ∩ (hHyperbolicAxis D hD htD).carrier).Nonempty :=
    ⟨γ 0, hL.subset hx, haxis.subset (mem_range_self 0)⟩
  obtain ⟨z, hzK, hzL⟩ := connected_invariant_inter_of_hyperbolic_axis_crossing
    D hD htD L hLne hcross K hK hKinv
  exact ⟨F z, (hKmem z).mp hzK, z, hL.symm.subset hzL, rfl⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
