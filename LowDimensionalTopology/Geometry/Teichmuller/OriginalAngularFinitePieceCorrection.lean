/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularDisjointCorrections
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCorrectedPantsCharts

/-! One actual source correction on an entire intrinsic pants, for every
selected occurrence of the given global cuff. Actual canonical collars are
pairwise disjoint, so all local formulas survive the finite composition.
Inactive labels use the identity, including nonadjacent source components. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- Three disjoint supported source corrections retain every one of
their actual local formulas under the literal finite composition. -/
theorem three_disjoint_supported_homeomorphs_comp
    {Y : Type} [TopologicalSpace Y] (F : Fin 3 → Y ≃ₜ Y) (U : Fin 3 → Set Y)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hF : ∀ i y, y ∉ U i → F i y = y) :
    ∀ i y, y ∈ U i → (((F 0).trans (F 1)).trans (F 2)) y = F i y := by
  have hfix (i j : Fin 3) (hne : i ≠ j) (y : Y) (hy : y ∈ U i) : F j y = y := by
    apply hF j
    exact fun h => disjoint_left.mp (hdisj hne) hy h
  have hmap (i : Fin 3) (y : Y) (hy : y ∈ U i) : F i y ∈ U i :=
    (homeomorph_mem_iff_of_fixed_compl (F i) (U i) (hF i) y).mpr hy
  intro i y hy
  fin_cases i
  · change F 2 (F 1 (F 0 y)) = F 0 y
    rw [hfix 0 1 (by decide) (F 0 y) (hmap 0 y hy), hfix 0 2 (by decide) (F 0 y) (hmap 0 y hy)]
  · change F 2 (F 1 (F 0 y)) = F 1 y
    rw [hfix 1 0 (by decide) y hy, hfix 1 2 (by decide) (F 1 y) (hmap 1 y hy)]
  · change F 2 (F 1 (F 0 y)) = F 2 y
    rw [hfix 2 0 (by decide) y hy, hfix 2 1 (by decide) y hy]

set_option backward.isDefEq.respectTransparency false in
/-- Produce ONE completed source correction for all actual local cuff
occurrences of the given full ambient period. Every active local formula
is preserved simultaneously, and off the global support the map is exactly
identity. The original source model, seed, kernel and labels are unchanged. -/
theorem OriginalFNIntrinsicPants.exists_finite_ambient_piece_corrections
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (active : Fin 3 → Prop)
    (hq : ∀ i, active i → Function.Injective ((global i).periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : ∀ i, active i → LiZhongQC.Covers M.halfPlaneCover A (global i).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    ∃ S : Fin 3 → Deck,
      (∀ i, active i → ∀ z, D.projection
        (LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S i) z) =
          LiZhongQC.adjustProjection M.halfPlaneCover Q z) ∧
      (∀ i, active i → range (D.cuff i).curve =
        LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S i) '' (HalfPlaneLine.vertical 0).carrier) ∧
      (∀ i, active i → LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S i) ''
        hCanonicalRegion (hLogDilationSL s) =
          (D.cuff i).tubularNeighborhood (collarHalfWidth (D.cuff i).length.toReal)) ∧
      ∀ t : ℝ, ∃ (side : Fin 3 → Fin 2) (H : closure D.kernel ≃ₜ closure D.kernel),
        (∀ i, active i → ∀ z, LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S i) z ∈ D.kernel →
          if side i = 0 then z.re < 0 else 0 < z.re) ∧
        (∀ i, active i → ∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz :
          LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S i) z ∈ closure D.kernel),
          (H ⟨LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S i) z, hz⟩).val =
            LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S i)
              (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 (side i) z)) ∧
        (∀ y, D.projection y.val ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q ''
          closedCanonicalSlopeBand s → H y = y) ∧
        ∀ y, (H y).val ∈ D.kernel ↔ y.val ∈ D.kernel := by
  classical
  let U (i : Fin 3) : Set (closure D.kernel) :=
    Subtype.val ⁻¹' (D.cuff i).tubularNeighborhood (collarHalfWidth (D.cuff i).length.toReal)
  have hex (i : Fin 3) : ∃ S : Deck,
      (active i → ∀ z, D.projection (LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q z) ∧
      (active i → range (D.cuff i).curve =
        LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) '' (HalfPlaneLine.vertical 0).carrier) ∧
      (active i → LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) ''
        hCanonicalRegion (hLogDilationSL s) =
          (D.cuff i).tubularNeighborhood (collarHalfWidth (D.cuff i).length.toReal)) ∧
      ∀ t : ℝ, ∃ (side : Fin 2) (F : closure D.kernel ≃ₜ closure D.kernel),
        (active i → ∀ z, LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) z ∈ D.kernel →
          if side = 0 then z.re < 0 else 0 < z.re) ∧
        (active i → ∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz :
          LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) z ∈ closure D.kernel),
          (F ⟨LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) z, hz⟩).val =
            LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S)
              (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 side z)) ∧
        (∀ y, D.projection y.val ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q ''
          closedCanonicalSlopeBand s → F y = y) ∧
        (∀ y, (F y).val ∈ D.kernel ↔ y.val ∈ D.kernel) ∧
        ∀ y, y ∉ U i → F y = y := by
    by_cases hi : active i
    · obtain ⟨S, _hS, hproject, haxis, hU, _hfront, hfamily⟩ :=
        OriginalFNIntrinsicPants.exists_ambient_collar_geometry_and_corrections
          D i (hq i hi) hp A Q s hs hAΓ (hcov i hi) hQA
      refine ⟨S, fun _ => hproject, fun _ => haxis, fun _ => hU, fun t => ?_⟩
      obtain ⟨side, F, hside, _hfill, hcollar, hoff, hopen, _hother⟩ := hfamily t
      refine ⟨side, F, fun _ => hside, fun _ => hcollar, ?_, hopen, ?_⟩
      · intro y hy
        apply hoff
        rintro ⟨z, hz, hzy⟩
        exact hy ⟨z, hz, (hproject z).symm.trans (congrArg D.projection hzy)⟩
      · intro y hy
        apply hoff
        rintro ⟨z, hz, hzy⟩
        apply hy
        change y.val ∈ (D.cuff i).tubularNeighborhood _
        rw [← hU]
        exact ⟨z, closedCanonicalSlopeBand_subset_strip s hz, hzy⟩
    · refine ⟨1, fun h => (hi h).elim, fun h => (hi h).elim, fun h => (hi h).elim,
        fun t => ⟨0, Homeomorph.refl _, fun h => (hi h).elim, fun h => (hi h).elim,
          fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩⟩
  choose S hproject haxis hU hfamily using hex
  refine ⟨S, hproject, haxis, hU, fun t => ?_⟩
  choose side F hside hcollar hoff hopen hfix using fun i : Fin 3 => hfamily i t
  have hdisj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    have ht : Disjoint (range (D.cuff i).curve) (range (D.cuff j).curve) := by
      apply disjoint_left.mpr
      intro x hxi hxj
      exact hij (D.cuff_index_eq_of_common_point hxi hxj)
    exact ((D.cuff i).disjoint_tubularNeighborhood_collarHalfWidth (D.cuff j)
      (D.simple i) (D.simple j) ht).preimage Subtype.val
  let H := ((F 0).trans (F 1)).trans (F 2)
  have hkeep := three_disjoint_supported_homeomorphs_comp F U hdisj hfix
  refine ⟨side, H, hside, ?_, ?_, ?_⟩
  · intro i hi z hz
    have hy : (⟨LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S i) z, hz⟩ : closure D.kernel) ∈ U i := by
      change LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S i) z ∈ (D.cuff i).tubularNeighborhood _
      rw [← hU i hi]
      exact ⟨z, z.property, rfl⟩
    exact (congrArg Subtype.val (hkeep i _ hy)).trans (hcollar i hi z hz)
  · intro y hy
    change F 2 (F 1 (F 0 y)) = y
    rw [hoff 0 y hy, hoff 1 y hy, hoff 2 y hy]
  · intro y
    exact (hopen 2 (F 1 (F 0 y))).trans ((hopen 1 (F 0 y)).trans (hopen 0 y))

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
