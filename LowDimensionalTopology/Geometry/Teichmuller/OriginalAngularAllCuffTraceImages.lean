/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularAllCuffTraceMaps
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCuffTraceImages

/-! The actual trace of every corrected intrinsic cuff is exactly the
whole marked original global cuff, for the SAME completed source H.
No orientation agreement or target-geodesic trace certificate is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The exact image formula holds for every local label, including both
active occurrences in a self-glued source piece and all inactive cuffs. -/
theorem OriginalFNRealization.corrected_piece_cuff_trace_images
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
    range (correctedCuffTraceMap (D.pants a) H m i) =
      m '' range (D.cuff (inc.copy.symm (a, i)).1).curve := by
  classical
  by_cases hi : (inc.copy.symm (a, i)).1 = j
  · exact completed_cuff_correction_trace_range
      (D.pants a) i (Q * S i) s hs (haxis i hi) t left (inc.copy.symm (a, i)).2 H (hH i hi) m
  · have hfix := OriginalFNRealization.completed_correction_fixes_inactive_cuff
      D j hp A Q s hs hAΓ hcov hQA a H hoff i hi
    apply correctedCuffTraceMap_range_of_cuff_surjective (D.pants a) H m i
    · intro x
      rw [hfix x]
      exact x.property
    · intro y
      exact ⟨y, congrArg Subtype.val (hfix y)⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
