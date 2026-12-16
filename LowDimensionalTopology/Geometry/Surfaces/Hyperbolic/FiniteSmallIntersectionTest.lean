/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleLiftDisplacementFiniteness
public import LowDimensionalTopology.Geometry.Surfaces.IntersectionSpectra
public import LowDimensionalTopology.Geometry.Surfaces.WeightedIntersectionClosure

/-! Pass finite tests on simple intersections to all limit spectra in the product topology. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
local notation "C₀" => EssentialSimpleCircle X
local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hR

theorem weighted_small_values_of_finite_tests (F : Finset (C₀))
    (h : ∀ K : ℕ, 0 < K → ∃ S : Set (A₀), S.Finite ∧
      ∀ a : A₀, ∃ b ∈ S, ∃ r ∈ F, K * ι a b ≤ 3 * ι a r.freeClass) :
    ∀ (f : NonnegativeSpectrum X),
      f ∈ nonzeroWeightedIntersectionSpectrumClosure R hg hR →
        ∀ ε : ℝ, 0 < ε → ∃ a : EssentialSimpleFreeClass X, (f a : ℝ) < ε := by
  intro f hf ε hε
  obtain ⟨B, hB⟩ := (F.finite_toSet.image (fun r => (f r.freeClass : ℝ))).bddAbove
  obtain ⟨K, hK⟩ := exists_nat_gt (max 0 (3 * B / ε))
  have hk : 0 < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
  obtain ⟨S, hS, hs⟩ := h K (Nat.cast_pos.mp hk)
  let T (b : A₀) (r : C₀) : Set (NonnegativeSpectrum X) :=
    {u | K * (u b : ℝ) ≤ 3 * (u r.freeClass : ℝ)}
  have hc : IsClosed (⋃ b ∈ S, ⋃ r ∈ (F : Set (C₀)), T b r) := by
    apply hS.isClosed_biUnion
    intro b _
    apply F.finite_toSet.isClosed_biUnion
    intro r _
    apply isClosed_le
    · exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply _))
    · exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply _))
  have hf' : f ∈ ⋃ b ∈ S, ⋃ r ∈ (F : Set (C₀)), T b r := by
    refine closure_minimal ?_ hc hf.1
    rintro _ ⟨⟨w,a⟩, rfl⟩
    obtain ⟨b, hb, r, hr, he⟩ := hs a
    refine mem_biUnion hb (mem_biUnion hr ?_)
    change K * (w.val * (ι a b : ℝ)) ≤ 3 * (w.val * (ι a r.freeClass : ℝ))
    rw [mul_left_comm, mul_left_comm (3 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ w.property.le
    exact_mod_cast he
  obtain ⟨b, _, hbr⟩ := mem_iUnion₂.mp hf'
  obtain ⟨r, hr, hfr⟩ := mem_iUnion₂.mp hbr
  have hrB : (f r.freeClass : ℝ) ≤ B := hB (mem_image_of_mem _ hr)
  refine ⟨b, (mul_lt_mul_iff_right₀ hk).mp ?_⟩
  have hK' := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hK)
  exact lt_of_le_of_lt (show K * (f b : ℝ) ≤ 3 * (f r.freeClass : ℝ) from hfr)
    (lt_of_le_of_lt (by gcongr : 3 * (f r.freeClass : ℝ) ≤ 3 * B) hK')

end LowDimensionalTopology.Geometry.Surfaces
