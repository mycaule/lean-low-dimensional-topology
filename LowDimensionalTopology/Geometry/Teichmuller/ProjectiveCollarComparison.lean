/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteSpectrumMinConvergence
public import LowDimensionalTopology.Geometry.Teichmuller.HalfOpenCollarExtension

/-! A proper filling mass turns a bounded additive error into a two-sided collar limit law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
variable {X : Type} [TopologicalSpace X]
local notation "A₀" => EssentialSimpleFreeClass X
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "W₀" => Ioi (0 : ℝ)
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
variable {κ J : Type*} (F : Finset κ) (hF : F.Nonempty) (a : κ → EssentialSimpleFreeClass X)

variable {Y : Type*} [TopologicalSpace Y] (f : Y → NonzeroNonnegativeSpectrum X)
variable (K : Finset (EssentialSimpleFreeClass X))

include K in
/-- The reciprocal minimum tends to zero at every new point of the
compactification lying in the same finite positive coordinate domain. -/
theorem tendsto_inv_testMin_of_proper_mass
    (hc : ∀ b : ℝ, IsCompact {y : Y | testMass K id (f y).val ≤ b})
    (hf : Continuous (π₀ ∘ f))
    (w : finiteSpectrumProjectiveDomain F a) (hw : w.val ∉ range (π₀ ∘ f))
    (u : J → Y) (hu : ∀ j, f (u j) ∈ positiveFiniteSpectrumDomain F a)
    (l : Filter J) (ht : Tendsto (fun j => π₀ (f (u j))) l (𝓝 w.val)) :
    Tendsto (fun j => (testMin F hF a (f (u j)).val)⁻¹) l (𝓝 (0 : ℝ)) := by
  let r : J → W₀ := fun j => ⟨(testMin F hF a (f (u j)).val)⁻¹,
    inv_pos.mpr ((mem_positiveFiniteSpectrumDomain_iff F hF a (f (u j))).mp (hu j))⟩
  let z := fun j => (r j, u j)
  let v := finiteSpectrumMinSection F hF a w
  have hv : π₀ v ∉ range (π₀ ∘ f) := by
    rwa [show π₀ v = w.val from projectivize_finiteSpectrumMinSection F hF a w]
  have hlim : Tendsto
      (fun p : W₀ × Y => scaleNonzeroNonnegativeSpectrumPositive p.1 (f p.2))
      (map z l) (𝓝 v) := by
    apply tendsto_map'_iff.mpr
    have hval := (projective_tendsto_iff_testMin_scale F hF a w (fun j => f (u j)) hu l).mp ht
    exact tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun b => tendsto_subtype_rng.mpr (hval b))
  exact tendsto_map'_iff.mp (tendsto_zero_scale_of_compact_mass f K hc hf hv hlim)

include K in
/-- The two families have the same nonzero projective limit at an added point
precisely when the second approaches it at vanishing reciprocal height. -/
theorem projective_collar_tendsto_iff
    (hc : ∀ b : ℝ, IsCompact {y : Y | testMass K id (f y).val ≤ b})
    (hf : Continuous (π₀ ∘ f))
    (w : finiteSpectrumProjectiveDomain F a) (hw : w.val ∉ range (π₀ ∘ f))
    (u : J → Y) (hu : ∀ j, f (u j) ∈ positiveFiniteSpectrumDomain F a)
    (v : J → NonzeroNonnegativeSpectrum X) (hv : ∀ j, v j ∈ positiveFiniteSpectrumDomain F a)
    (he : ∀ j, testMin F hF a (v j).val = testMin F hF a (f (u j)).val)
    (hb : ∀ b : A₀, ∃ C : ℝ, ∀ j, ((v j).val b : ℝ) ≤ (f (u j)).val b ∧
      ((f (u j)).val b : ℝ) ≤ (v j).val b + C)
    (l : Filter J) :
    Tendsto (fun j => π₀ (f (u j))) l (𝓝 w.val) ↔
      Tendsto (fun j => π₀ (v j)) l (𝓝 w.val) ∧
      Tendsto (fun j => (testMin F hF a (f (u j)).val)⁻¹) l (𝓝 (0 : ℝ)) := by
  have hcomp (hz : Tendsto (fun j => (testMin F hF a (f (u j)).val)⁻¹) l (𝓝 (0 : ℝ))) :
      Tendsto (fun j => π₀ (f (u j))) l (𝓝 w.val) ↔ Tendsto (fun j => π₀ (v j)) l (𝓝 w.val) := by
    rw [projective_tendsto_iff_testMin_scale F hF a w (fun j => f (u j)) hu l,
      projective_tendsto_iff_testMin_scale F hF a w v hv l]
    refine forall_congr' fun b => ?_
    simp only [he]
    obtain ⟨C, hC⟩ := hb b
    exact tendsto_iff_of_scale_additive_bounds hz (fun j =>
      inv_pos.mpr ((mem_positiveFiniteSpectrumDomain_iff F hF a (f (u j))).mp (hu j))) hC
  exact ⟨fun h =>
    let hz := tendsto_inv_testMin_of_proper_mass F hF a f K hc hf w hw u hu l h
    ⟨(hcomp hz).mp h, hz⟩, fun h => (hcomp h.2).mpr h.1⟩

end LowDimensionalTopology.Geometry.Teichmuller
