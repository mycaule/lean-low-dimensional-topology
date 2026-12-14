/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Path variation adapted from TauCetiProject/TauCeti at
d91980bdc255e6e50506be147ad9bcb88eb9fcc0, TauCeti/Topology/Path/Variation.lean.
The scoped infimum argument follows TauCeti/Topology/MetricSpace/Intrinsic/Basic.lean.
The region restriction and the endpoint comparison are specific to this project. -/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompletedPantsLocalGeometry
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! The actual variation infimum inside a retained open cut piece. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces

section Variation
variable {X : Type*} [TopologicalSpace X] {x y z : X}

variable [WeakPseudoEMetricSpace X]

/-- Extending a path to the real line preserves its variation on every subset of its original
parameter interval. -/
private theorem eVariationOn_extend_image (γ : Path x y) (s : Set I) :
    eVariationOn γ.extend (Subtype.val '' s) = eVariationOn γ s := by
  rw [← eVariationOn.comp_eq_of_monotoneOn γ.extend Subtype.val
    (fun _ _ _ _ h ↦ h)]
  exact eVariationOn.eq_of_eqOn fun t _ ↦ γ.extend_extends' t

/-- The variation of a path's real extension on `[0, 1]` is its intrinsic length. -/
private theorem eVariationOn_extend (γ : Path x y) :
    eVariationOn γ.extend (Icc 0 1) = eVariationOn γ univ := by
  simpa only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq, unitInterval] using
    eVariationOn_extend_image γ univ

/-- The length of a concatenation is the sum of the two path lengths. No rectifiability
hypothesis is required. -/
private theorem eVariationOn_trans (γ : Path x y) (δ : Path y z) :
    eVariationOn (γ.trans δ) univ = eVariationOn γ univ + eVariationOn δ univ := by
  have hleft : eVariationOn (γ.trans δ).extend (Icc 0 (1 / 2)) =
      eVariationOn γ.extend (Icc 0 1) := by
    rw [eVariationOn.eq_of_eqOn (f' := γ.extend ∘ (2 * ·)) (s := Icc 0 (1 / 2))
        fun t ht ↦ γ.extend_trans_of_le_half δ ht.2,
      eVariationOn.comp_eq_of_monotoneOn _ _ fun _ _ _ _ h ↦ by linarith]
    norm_num [image_mul_left_Icc']
  have hright : eVariationOn (γ.trans δ).extend (Icc (1 / 2) 1) =
      eVariationOn δ.extend (Icc 0 1) := by
    rw [eVariationOn.eq_of_eqOn (f' := δ.extend ∘ (2 * · - 1)) (s := Icc (1 / 2) 1)
        fun t ht ↦ γ.extend_trans_of_half_le δ ht.1,
      eVariationOn.comp_eq_of_monotoneOn _ _ fun _ _ _ _ h ↦ by linarith]
    norm_num [sub_eq_add_neg, image_affine_Icc']
  have hadd := eVariationOn.Icc_add_Icc (γ.trans δ).extend (s := univ)
    (a := 0) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) (mem_univ _)
  simpa only [univ_inter, hleft, hright, eVariationOn_extend] using hadd.symm

end Variation

variable {S : Type} [TopologicalSpace S]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {P : Set S}

/-- The triangle inequality uses actual paths that stay inside this region. -/
theorem originalRegionLengthInf_triangle
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (a b c : P) :
    originalRegionLengthInf G P a c ≤
      originalRegionLengthInf G P a b + originalRegionLengthInf G P b c := by
  let := G.metric.replaceTopology G.topology_eq
  apply ENNReal.le_iInf_add_iInf
  intro γ δ
  apply ENNReal.le_iInf_add_iInf
  intro hγ hδ
  have h : ∀ t, (γ.trans δ) t ∈ P := by
    intro t
    have hmem : (γ.trans δ) t ∈ range γ ∪ range δ := by
      rw [← Path.trans_range]
      exact mem_range_self t
    rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact hu ▸ hγ u
    · exact hu ▸ hδ u
  rw [← eVariationOn_trans]
  exact iInf_le_of_le (γ.trans δ) (iInf_le _ h)

end LowDimensionalTopology.Geometry.Surfaces
