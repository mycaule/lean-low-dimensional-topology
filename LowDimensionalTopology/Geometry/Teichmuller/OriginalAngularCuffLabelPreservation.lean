/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularAllCuffTraceImages

/-! The SAME completed source correction preserves every literal local
cuff in both directions. The proof distinguishes intrinsic labels even
when their original global projections coincide. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {global : Fin 3 → OriginalClosedGeodesic M}

/-- Actual preservation onto a specified intrinsic cuff implies the
literal label equivalence under the same whole completed homeomorphism. -/
theorem completed_cuff_mem_iff_of_preserving_surjective
    (P : OriginalFNIntrinsicPants M C global)
    (H : closure P.kernel ≃ₜ closure P.kernel) (i : Fin 3)
    (hpres : ∀ x : range (P.cuff i).curve,
      (H ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩).val ∈ range (P.cuff i).curve)
    (honto : ∀ y : range (P.cuff i).curve, ∃ x : range (P.cuff i).curve,
      (H ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩).val = y.val)
    (y : closure P.kernel) :
    (H y).val ∈ range (P.cuff i).curve ↔ y.val ∈ range (P.cuff i).curve := by
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := honto ⟨(H y).val, hy⟩
    have he : (⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩ : closure P.kernel) = y :=
      H.injective (Subtype.ext hx)
    exact (congrArg Subtype.val he) ▸ x.property
  · intro hy
    exact hpres ⟨y.val, hy⟩

/-- Translation on the same complete original covering line preserves
that SAME cuff label, not just its image under the ambient projection. -/
theorem completed_cuff_mem_iff_of_translation
    (P : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    (H : closure P.kernel ≃ₜ closure P.kernel)
    (γ : ℝ → ℍ) (κ : ℝ → ℝ) (a : ℝ)
    (hproj : ∀ r, P.model.halfPlaneCover (γ (κ r)) = (P.cuff i).curve r)
    (hqγ : ∀ r, P.model.halfPlaneCover (γ r) ∈ range (P.cuff i).curve)
    (hH : ∀ r (hr : P.model.halfPlaneCover (γ r) ∈ closure P.kernel),
      (H ⟨P.model.halfPlaneCover (γ r), hr⟩).val = P.model.halfPlaneCover (γ (a + r)))
    (y : closure P.kernel) :
    (H y).val ∈ range (P.cuff i).curve ↔ y.val ∈ range (P.cuff i).curve := by
  apply completed_cuff_mem_iff_of_preserving_surjective P H i
  · intro x
    obtain ⟨r, hr⟩ := x.property
    have hp : P.model.halfPlaneCover (γ (κ r)) = x.val := (hproj r).trans hr
    have hh := hH (κ r) (intrinsic_cuff_subset_closed_kernel P i (hqγ (κ r)))
    have he : (⟨P.model.halfPlaneCover (γ (κ r)),
        intrinsic_cuff_subset_closed_kernel P i (hqγ (κ r))⟩ : closure P.kernel) =
          ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩ := Subtype.ext hp
    rw [he] at hh
    rw [hh]
    exact hqγ _
  · intro x
    obtain ⟨r, hr⟩ := x.property
    let z := P.model.halfPlaneCover (γ (κ r - a))
    have hz : z ∈ range (P.cuff i).curve := hqγ _
    refine ⟨⟨z, hz⟩, ?_⟩
    have hh := hH (κ r - a) (intrinsic_cuff_subset_closed_kernel P i hz)
    change (H ⟨z, intrinsic_cuff_subset_closed_kernel P i hz⟩).val = x.val
    rw [hh]
    have he : a + (κ r - a) = κ r := by ring
    rw [he, hproj, hr]

/-- The whole canonical-collar formula proves two-sided preservation of
its literal intrinsic cuff label, with all clocks constructed internally. -/
theorem completed_cuff_correction_mem_iff
    (P : OriginalFNIntrinsicPants M C global) (i : Fin 3) (Q : Deck) (s : ℝ) (hs : 0 < s)
    (haxis : range (P.cuff i).curve =
      LiZhongQC.adjustProjection P.model.halfPlaneCover Q '' (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (left c : Fin 2) (H : closure P.kernel ≃ₜ closure P.kernel)
    (hH : ∀ (z : hCanonicalRegion (hLogDilationSL s))
      (hz : LiZhongQC.adjustProjection P.model.halfPlaneCover Q z ∈ closure P.kernel),
      (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover Q z, hz⟩).val =
        LiZhongQC.adjustProjection P.model.halfPlaneCover Q
          (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z))
    (y : closure P.kernel) :
    (H y).val ∈ range (P.cuff i).curve ↔ y.val ∈ range (P.cuff i).curve := by
  obtain ⟨γ, κ, a, _hγ, _hκc, _hκm, hproj, _hper, hqγ, htrans⟩ :=
    completed_cuff_correction_exists_translation P i Q s hs haxis t left c H hH
  exact completed_cuff_mem_iff_of_translation P i H γ κ a hproj hqγ htrans y

set_option backward.isDefEq.respectTransparency false in
/-- Every literal local label of the SAME completed source H is preserved
in both directions. Inactive cuffs are fixed; active copies translate
within their own cuff. Self-gluing does not identify these labels. -/
theorem OriginalFNRealization.corrected_piece_cuff_label_iff
    {g : ℕ} {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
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
    (i : Fin 3) (y : closure (D.pants a).kernel) :
    (H y).val ∈ range ((D.pants a).cuff i).curve ↔ y.val ∈ range ((D.pants a).cuff i).curve := by
  classical
  by_cases hi : (inc.copy.symm (a, i)).1 = j
  · exact completed_cuff_correction_mem_iff (D.pants a) i (Q * S i) s hs (haxis i hi)
      t left (inc.copy.symm (a, i)).2 H (hH i hi) y
  · have hfix := OriginalFNRealization.completed_correction_fixes_inactive_cuff
      D j hp A Q s hs hAΓ hcov hQA a H hoff i hi
    apply completed_cuff_mem_iff_of_preserving_surjective (D.pants a) H i
    · intro x
      rw [hfix x]
      exact x.property
    · intro x
      exact ⟨x, congrArg Subtype.val (hfix x)⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
