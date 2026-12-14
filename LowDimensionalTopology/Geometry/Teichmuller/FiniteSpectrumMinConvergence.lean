/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickePositivePantsRemainder
public import LowDimensionalTopology.Geometry.Surfaces.FiniteSpectrumMinSlice

/-! Limit comparison in the minimum slice of a projective spectrum. -/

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

/-- Ray convergence in a finite positive domain is exactly coordinatewise
convergence with the reciprocal minimum used as the scale. -/
theorem projective_tendsto_iff_testMin_scale
    (w : finiteSpectrumProjectiveDomain F a)
    (u : J → NonzeroNonnegativeSpectrum X) (hu : ∀ j, u j ∈ positiveFiniteSpectrumDomain F a)
    (l : Filter J) :
    Tendsto (fun j => π₀ (u j)) l (𝓝 w.val) ↔
      ∀ b : A₀, Tendsto (fun j =>
        (testMin F hF a (u j).val)⁻¹ * ((u j).val b : ℝ)) l
        (𝓝 ((finiteSpectrumMinSection F hF a w).val b : ℝ)) := by
  let r : J → finiteSpectrumProjectiveDomain F a :=
    fun j => ⟨π₀ (u j), mem_image_of_mem _ (hu j)⟩
  let z := fun j => normalizeFiniteSpectrum F hF a ⟨u j, hu j⟩
  have he (j) : finiteSpectrumMinSection F hF a (r j) = z j :=
    finiteSpectrumMinSection_eq_normalize F hF a (r j) ⟨u j, hu j⟩ rfl
  constructor
  · intro h b
    have hr : Tendsto r l (𝓝 w) := tendsto_subtype_rng.mpr h
    have hz : Tendsto z l (𝓝 (finiteSpectrumMinSection F hF a w)) :=
      ((continuous_finiteSpectrumMinSection F hF a).continuousAt.tendsto.comp hr).congr'
        (Eventually.of_forall he)
    exact tendsto_subtype_rng.mp (tendsto_pi_nhds.mp (tendsto_subtype_rng.mp hz) b)
  · intro h
    have hz : Tendsto z l (𝓝 (finiteSpectrumMinSection F hF a w)) :=
      tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun b => tendsto_subtype_rng.mpr (h b))
    rw [← projectivize_finiteSpectrumMinSection F hF a w]
    exact (isQuotientMap_projectivizeNonnegativeSpectrum.continuous.continuousAt.tendsto.comp
      hz).congr' (Eventually.of_forall fun j => projectivize_normalizeFiniteSpectrum F hF a ⟨u j, hu j⟩)

/-- Vanishing scale makes a bounded additive comparison reversible at a
limit, even if the two families have different base spaces. -/
theorem tendsto_iff_of_scale_additive_bounds {l : Filter J} {r u v : J → ℝ}
    {x C : ℝ} (hr : Tendsto r l (𝓝 0)) (hp : ∀ t, 0 < r t)
    (h : ∀ t, v t ≤ u t ∧ u t ≤ v t + C) :
    Tendsto (fun t => r t * u t) l (𝓝 x) ↔ Tendsto (fun t => r t * v t) l (𝓝 x) := by
  refine ⟨fun ht => tendsto_of_scale_additive_bounds hr hp ht (Eventually.of_forall h), ?_⟩
  intro ht
  have hu : Tendsto (fun t => r t * v t + r t * C) l (𝓝 x) := by
    simpa only [zero_mul, add_zero] using ht.add (hr.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hu ?_ ?_
  · exact Eventually.of_forall fun i => mul_le_mul_of_nonneg_left (h i).1 (hp i).le
  · exact Eventually.of_forall fun i => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h i).2 (hp i).le

end LowDimensionalTopology.Geometry.Teichmuller
