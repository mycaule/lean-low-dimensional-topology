/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCuffTraceHomotopy

/-! Every full intrinsic cuff of the SAME actual completed piece has a
continuous injective marked trace map and its genuine original full-loop
free homotopy. Inactive labels are pointwise fixed, while every active
copy uses the prescribed original book-left half correction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- All three trace maps come from the same completed H. Their full free
classes retain the actual own-cuff orientation; no orientation agreement
between an intrinsic cuff and its global projection is presumed. -/
theorem OriginalFNRealization.corrected_piece_cuff_trace_embeddings
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (a : Fin (2 * g - 2)) (S : Fin 3 → Deck)
    (haxis : ∀ i, (inc.copy.symm (a, i)).1 = j → range ((D.pants a).cuff i).curve =
      LiZhongQC.adjustProjection (D.pants a).model.halfPlaneCover (Q * S i) ''
        (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (left : Fin 2) (H : closure (D.pants a).kernel ≃ₜ closure (D.pants a).kernel)
    (hH : ∀ i, (inc.copy.symm (a, i)).1 = j → ∀ (z : hCanonicalRegion (hLogDilationSL s))
      (hz : LiZhongQC.adjustProjection (D.pants a).model.halfPlaneCover (Q * S i) z ∈
        closure (D.pants a).kernel),
      (H ⟨LiZhongQC.adjustProjection (D.pants a).model.halfPlaneCover (Q * S i) z, hz⟩).val =
        LiZhongQC.adjustProjection (D.pants a).model.halfPlaneCover (Q * S i)
          (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left
            (inc.copy.symm (a, i)).2 z))
    (hoff : ∀ y, (D.pants a).projection y.val ∉
      LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s → H y = y)
    (m : X ≃ₜ Y) (i : Fin 3) :
    Function.Injective (correctedCuffTraceMap (D.pants a) H m i) ∧
      LiZhongQC.FreelyHomotopic
        (originalCuffTraceLoop ((D.pants a).cuff i) (correctedCuffTraceMap (D.pants a) H m i))
        ⟨m ((D.pants a).projection ((D.pants a).cuff i).toLoop.1),
          ((D.pants a).cuff i).toLoop.2.map (m.continuous.comp (D.pants a).projection.continuous)⟩ := by
  classical
  by_cases hi : (inc.copy.symm (a, i)).1 = j
  · exact completed_cuff_correction_trace_embedding_and_freeHomotopy
      (D.pants a) i (Q * S i) s hs (haxis i hi) t left (inc.copy.symm (a, i)).2 H (hH i hi) m
  · have hfix := OriginalFNRealization.completed_correction_fixes_inactive_cuff
      D j hp A Q s hs hAΓ hcov hQA a H hoff i hi
    have hpres (x : range ((D.pants a).cuff i).curve) :
        (H ⟨x.val, intrinsic_cuff_subset_closed_kernel (D.pants a) i x.property⟩).val ∈
          range ((D.pants a).cuff i).curve := by
      rw [hfix x]
      exact x.property
    refine ⟨correctedCuffTraceMap_injective (D.pants a) H m i hpres, ?_⟩
    apply LiZhongQC.s30b_fh_of_eq
    intro r
    change m ((D.pants a).projection
      (H ⟨((D.pants a).cuff i).curve r,
        intrinsic_cuff_subset_closed_kernel (D.pants a) i (mem_range_self (r : ℝ))⟩).val) =
          m ((D.pants a).projection (((D.pants a).cuff i).curve r))
    rw [hfix ⟨((D.pants a).cuff i).curve r, mem_range_self (r : ℝ)⟩]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
