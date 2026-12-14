/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCuffAxisTranslation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffTracePositiveClock

/-! The SAME whole-source correction induces an actual continuous
embedding of each corrected cuff. Its original full loop is freely
homotopic to the unchanged marked original loop, by a genuine translation
homotopy on the complete covering line. No curve direction is replaced. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- An actual full-cuff translation supplies both the continuous trace
embedding and its genuine full original free homotopy. -/
theorem corrected_cuff_trace_embedding_and_freeHomotopy_of_translation
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    (H : closure P.kernel ≃ₜ closure P.kernel) (m : X ≃ₜ Y)
    (γ : ℝ → ℍ) (κ : ℝ → ℝ) (a : ℝ)
    (hγ : Continuous γ) (hκc : Continuous κ) (hκm : StrictMono κ)
    (hproj : ∀ r, P.model.halfPlaneCover (γ (κ r)) = (P.cuff i).curve r)
    (hper : ∀ r, κ (r + 1) = κ r + (P.cuff i).length.toReal)
    (hqγ : ∀ r, P.model.halfPlaneCover (γ r) ∈ range (P.cuff i).curve)
    (hH : ∀ r (hr : P.model.halfPlaneCover (γ r) ∈ closure P.kernel),
      (H ⟨P.model.halfPlaneCover (γ r), hr⟩).val = P.model.halfPlaneCover (γ (a + r))) :
    Function.Injective (correctedCuffTraceMap P H m i) ∧
      LiZhongQC.FreelyHomotopic
        (originalCuffTraceLoop (P.cuff i) (correctedCuffTraceMap P H m i))
        ⟨m (P.projection (P.cuff i).toLoop.1),
          (P.cuff i).toLoop.2.map (m.continuous.comp P.projection.continuous)⟩ := by
  have hκs := positive_periodic_clock_surjective κ hκc hκm
    (P.cuff i).length.toReal (P.cuff i).length_toReal_pos hper
  have htrans (r : ℝ) :
      (H ⟨(P.cuff i).curve r,
        intrinsic_cuff_subset_closed_kernel P i (mem_range_self r)⟩).val =
          P.model.halfPlaneCover (γ (a + κ r)) := by
    have hh := hH (κ r) (intrinsic_cuff_subset_closed_kernel P i (hqγ (κ r)))
    simpa only [hproj] using hh
  have hpres (x : range (P.cuff i).curve) :
      (H ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩).val ∈ range (P.cuff i).curve := by
    obtain ⟨r, hr⟩ := x.property
    have hh := htrans r
    have he : (⟨(P.cuff i).curve r,
        intrinsic_cuff_subset_closed_kernel P i (mem_range_self r)⟩ : closure P.kernel) =
          ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩ := Subtype.ext hr
    rw [he] at hh
    rw [hh]
    exact hqγ _
  refine ⟨correctedCuffTraceMap_injective P H m i hpres, ?_⟩
  have hpper (r : ℝ) : P.model.halfPlaneCover (γ (r + (P.cuff i).length.toReal)) =
      P.model.halfPlaneCover (γ r) := by
    obtain ⟨v, hv⟩ := hκs r
    rw [← hv, ← hper, hproj, hproj, (P.cuff i).periodic]
  let K : C(I × I, Y) := ⟨fun u =>
    m (P.projection (P.model.halfPlaneCover (γ ((1 - (u.1 : ℝ)) * a + κ (u.2 : ℝ))))),
    m.continuous.comp (P.projection.continuous.comp
      (P.model.halfPlaneCover_covering.continuous.comp (hγ.comp (by fun_prop))))⟩
  refine ⟨K, ?_, ?_, ?_⟩
  · intro r
    change m (P.projection (P.model.halfPlaneCover (γ ((1 - (0 : ℝ)) * a + κ (r : ℝ))))) =
      m (P.projection (H ⟨(P.cuff i).curve r,
        intrinsic_cuff_subset_closed_kernel P i (mem_range_self (r : ℝ))⟩).val)
    simp only [sub_zero, one_mul]
    rw [htrans]
  · intro r
    change m (P.projection (P.model.halfPlaneCover (γ ((1 - (1 : ℝ)) * a + κ (r : ℝ))))) =
      m (P.projection ((P.cuff i).curve r))
    simp only [sub_self, zero_mul, zero_add, hproj]
  · intro u
    change m (P.projection (P.model.halfPlaneCover (γ ((1 - (u : ℝ)) * a + κ 0)))) =
      m (P.projection (P.model.halfPlaneCover (γ ((1 - (u : ℝ)) * a + κ 1))))
    have he := hper 0
    rw [zero_add] at he
    rw [he, ← add_assoc, hpper]

set_option backward.isDefEq.respectTransparency false in
/-- The whole canonical-collar formula of the actual completed source
map automatically gives the actual cuff embedding and full oriented free
homotopy. No cuff orientation or homotopy certificate is an input. -/
theorem completed_cuff_correction_trace_embedding_and_freeHomotopy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C global) (i : Fin 3) (Q : Deck) (s : ℝ) (hs : 0 < s)
    (haxis : range (P.cuff i).curve =
      LiZhongQC.adjustProjection P.model.halfPlaneCover Q '' (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (left c : Fin 2) (H : closure P.kernel ≃ₜ closure P.kernel)
    (hH : ∀ (z : hCanonicalRegion (hLogDilationSL s))
      (hz : LiZhongQC.adjustProjection P.model.halfPlaneCover Q z ∈ closure P.kernel),
      (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover Q z, hz⟩).val =
        LiZhongQC.adjustProjection P.model.halfPlaneCover Q
          (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z))
    (m : X ≃ₜ Y) :
    Function.Injective (correctedCuffTraceMap P H m i) ∧
      LiZhongQC.FreelyHomotopic
        (originalCuffTraceLoop (P.cuff i) (correctedCuffTraceMap P H m i))
        ⟨m (P.projection (P.cuff i).toLoop.1),
          (P.cuff i).toLoop.2.map (m.continuous.comp P.projection.continuous)⟩ := by
  obtain ⟨γ, κ, a, hγ, hκc, hκm, hproj, hper, hqγ, htrans⟩ :=
    completed_cuff_correction_exists_translation P i Q s hs haxis t left c H hH
  exact corrected_cuff_trace_embedding_and_freeHomotopy_of_translation P i H m γ κ a
    hγ.1.continuous hκc hκm hproj hper hqγ htrans

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
