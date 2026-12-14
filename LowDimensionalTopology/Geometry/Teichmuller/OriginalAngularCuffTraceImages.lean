/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCuffTraceHomotopy

/-! Exact images of the actual corrected cuff maps. Translation on the
complete covering line proves surjectivity on the SAME intrinsic cuff;
its original projection homeomorphism then identifies the whole marked
global trace. No agreement of intrinsic and global curve orientations is
needed for this statement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : ClosedRiemannSurface X} {M : HyperbolicSurfaceModel R.toRiemannSurface}
  {C : Set X} {global : Fin 3 → OriginalClosedGeodesic M}

/-- The actual cuff projection identifies the full corrected image once
the same completed H maps that intrinsic cuff onto itself. -/
theorem correctedCuffTraceMap_range_of_cuff_surjective
    (P : OriginalFNIntrinsicPants M C global)
    (H : closure P.kernel ≃ₜ closure P.kernel) (m : X ≃ₜ Y) (i : Fin 3)
    (hpres : ∀ x : range (P.cuff i).curve,
      (H ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩).val ∈ range (P.cuff i).curve)
    (honto : ∀ y : range (P.cuff i).curve, ∃ x : range (P.cuff i).curve,
      (H ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩).val = y.val) :
    range (correctedCuffTraceMap P H m i) = m '' range (global i).curve := by
  apply subset_antisymm
  · rintro y ⟨x, rfl⟩
    have hx := (P.cuffMap i ⟨_, hpres x⟩).property
    rw [P.cuffMap_val] at hx
    exact ⟨_, hx, rfl⟩
  · rintro y ⟨z, hz, rfl⟩
    let v := (P.cuffMap i).symm ⟨z, hz⟩
    obtain ⟨x, hx⟩ := honto v
    refine ⟨x, ?_⟩
    change m (P.projection (H ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩).val) = m z
    rw [hx]
    apply congrArg m
    exact (P.cuffMap_val i v).symm.trans
      (congrArg Subtype.val ((P.cuffMap i).apply_symm_apply ⟨z, hz⟩))

/-- A genuine covering-line translation is onto the whole original cuff,
including every point under an arbitrary original full parametrization. -/
theorem correctedCuffTraceMap_range_of_translation
    (P : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    (H : closure P.kernel ≃ₜ closure P.kernel) (m : X ≃ₜ Y)
    (γ : ℝ → ℍ) (κ : ℝ → ℝ) (a : ℝ)
    (hproj : ∀ r, P.model.halfPlaneCover (γ (κ r)) = (P.cuff i).curve r)
    (hqγ : ∀ r, P.model.halfPlaneCover (γ r) ∈ range (P.cuff i).curve)
    (hH : ∀ r (hr : P.model.halfPlaneCover (γ r) ∈ closure P.kernel),
      (H ⟨P.model.halfPlaneCover (γ r), hr⟩).val = P.model.halfPlaneCover (γ (a + r))) :
    range (correctedCuffTraceMap P H m i) = m '' range (global i).curve := by
  have htrans (r : ℝ) :
      (H ⟨(P.cuff i).curve r,
        intrinsic_cuff_subset_closed_kernel P i (mem_range_self r)⟩).val =
          P.model.halfPlaneCover (γ (a + κ r)) := by
    have hh := hH (κ r) (intrinsic_cuff_subset_closed_kernel P i (hqγ (κ r)))
    simpa only [hproj] using hh
  apply correctedCuffTraceMap_range_of_cuff_surjective P H m i
  · intro x
    obtain ⟨r, hr⟩ := x.property
    have hh := htrans r
    have he : (⟨(P.cuff i).curve r,
        intrinsic_cuff_subset_closed_kernel P i (mem_range_self r)⟩ : closure P.kernel) =
          ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩ := Subtype.ext hr
    rw [he] at hh
    rw [hh]
    exact hqγ _
  · intro y
    obtain ⟨r, hr⟩ := y.property
    let z := P.model.halfPlaneCover (γ (κ r - a))
    have hz : z ∈ range (P.cuff i).curve := hqγ _
    refine ⟨⟨z, hz⟩, ?_⟩
    have hh := hH (κ r - a) (intrinsic_cuff_subset_closed_kernel P i hz)
    change (H ⟨z, intrinsic_cuff_subset_closed_kernel P i hz⟩).val = y.val
    rw [hh]
    have he : a + (κ r - a) = κ r := by ring
    rw [he, hproj, hr]

/-- The actual whole canonical-collar formula proves the exact marked
image of this intrinsic cuff, without a target trace or direction input. -/
theorem completed_cuff_correction_trace_range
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
    range (correctedCuffTraceMap P H m i) = m '' range (global i).curve := by
  obtain ⟨γ, κ, a, _hγ, _hκc, _hκm, hproj, _hper, hqγ, htrans⟩ :=
    completed_cuff_correction_exists_translation P i Q s hs haxis t left c H hH
  exact correctedCuffTraceMap_range_of_translation P i H m γ κ a hproj hqγ htrans

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
