/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCopyCollarGeometry

/-! Compose the two genuine inward corrections when both copies of one
global cuff lie on the SAME intrinsic pants. Disjointness is proved from
the actual three intrinsic cuff traces and the canonical collar theorem.
The combined map retains both complete collar formulas simultaneously. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- An actual homeomorphism supported in an open piece preserves that piece. -/
theorem homeomorph_mem_iff_of_fixed_compl
    {Y : Type} [TopologicalSpace Y] (F : Y ≃ₜ Y) (U : Set Y)
    (hF : ∀ y ∉ U, F y = y) (x : Y) : F x ∈ U ↔ x ∈ U := by
  constructor
  · intro hx
    by_contra h
    rw [hF x h] at hx
    exact h hx
  · intro hx
    by_contra h
    have he := hF (F x) h
    have hxF : F x = x := F.injective he
    exact h (hxF.symm ▸ hx)

set_option backward.isDefEq.respectTransparency false in
/-- Two actual disjoint supported corrections retain each original local
formula after composition, with no overlap equality postulated. -/
theorem disjoint_supported_homeomorphs_comp
    {Y : Type} [TopologicalSpace Y] (F : Fin 2 → Y ≃ₜ Y) (U : Fin 2 → Set Y)
    (hdisj : Disjoint (U 0) (U 1)) (hF : ∀ c y, y ∉ U c → F c y = y) :
    ∀ c y, y ∈ U c → ((F 0).trans (F 1)) y = F c y := by
  intro c y hy
  fin_cases c
  · change F 1 (F 0 y) = F 0 y
    apply hF 1
    intro h
    exact disjoint_left.mp hdisj
      ((homeomorph_mem_iff_of_fixed_compl (F 0) (U 0) (hF 0) y).mpr hy) h
  · change F 1 (F 0 y) = F 1 y
    have hnot : y ∉ U 0 := fun h => disjoint_left.mp hdisj h hy
    rw [hF 0 y hnot]

set_option backward.isDefEq.respectTransparency false in
/-- Given the actual two different intrinsic cuff labels over the same
ambient full period, produce ONE whole-source correction retaining BOTH
literal elementary formulas. This includes global self-gluing. -/
theorem OriginalFNIntrinsicPants.exists_two_ambient_collar_corrections
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (ι : Fin 2 → Fin 3)
    (hι : Function.Injective ι)
    (hq : ∀ c, Function.Injective ((global (ι c)).periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : ∀ c, LiZhongQC.Covers M.halfPlaneCover A (global (ι c)).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    ∃ S : Fin 2 → Deck,
      (∀ c z, D.projection (LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S c) z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q z) ∧
      ∀ t : ℝ, ∃ (side : Fin 2 → Fin 2) (H : closure D.kernel ≃ₜ closure D.kernel),
        (∀ c z, LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S c) z ∈ D.kernel →
          if side c = 0 then z.re < 0 else 0 < z.re) ∧
        (∀ c (z : hCanonicalRegion (hLogDilationSL s)) (hz :
          LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S c) z ∈ closure D.kernel),
          (H ⟨LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S c) z, hz⟩).val =
            LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S c)
              (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 (side c) z)) ∧
        (∀ y, y.val ∉ ⋃ c : Fin 2,
          LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S c) '' closedCanonicalSlopeBand s → H y = y) ∧
        (∀ y, (H y).val ∈ D.kernel ↔ y.val ∈ D.kernel) ∧
        ∀ k : Fin 3, k ∉ range ι → ∀ y : closure D.kernel,
          y.val ∈ range (D.cuff k).curve → H y = y := by
  choose S _hS hproject _haxis hU _hfront hfamily using fun c : Fin 2 =>
    OriginalFNIntrinsicPants.exists_ambient_collar_geometry_and_corrections
      D (ι c) (hq c) hp A Q s hs hAΓ (hcov c) hQA
  refine ⟨S, hproject, fun t => ?_⟩
  choose side F hside _hfill hcollar hoff hopen hother using fun c : Fin 2 => hfamily c t
  let pOwn (c : Fin 2) := LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S c)
  let U (c : Fin 2) : Set (closure D.kernel) :=
    Subtype.val ⁻¹' (pOwn c '' hCanonicalRegion (hLogDilationSL s))
  have htraceDisj : Disjoint (range (D.cuff (ι 0)).curve) (range (D.cuff (ι 1)).curve) := by
    apply disjoint_left.mpr
    intro x hx0 hx1
    have he := hι (D.cuff_index_eq_of_common_point hx0 hx1)
    exact (show (0 : Fin 2) ≠ 1 by decide) he
  have hdisj : Disjoint (U 0) (U 1) := by
    have h := (D.cuff (ι 0)).disjoint_tubularNeighborhood_collarHalfWidth (D.cuff (ι 1))
      (D.simple (ι 0)) (D.simple (ι 1)) htraceDisj
    change Disjoint (Subtype.val ⁻¹' (pOwn 0 '' _)) (Subtype.val ⁻¹' (pOwn 1 '' _))
    rw [hU 0, hU 1]
    exact h.preimage Subtype.val
  have hFU (c : Fin 2) (y : closure D.kernel) (hy : y ∉ U c) : F c y = y := by
    apply hoff c
    rintro ⟨z, hz, hzy⟩
    exact hy ⟨z, closedCanonicalSlopeBand_subset_strip s hz, hzy⟩
  let H := (F 0).trans (F 1)
  have hkeep := disjoint_supported_homeomorphs_comp F U hdisj hFU
  refine ⟨side, H, hside, ?_, ?_, ?_, ?_⟩
  · intro c z hz
    have hy : (⟨pOwn c z, hz⟩ : closure D.kernel) ∈ U c := ⟨z, z.property, rfl⟩
    exact (congrArg Subtype.val (hkeep c ⟨pOwn c z, hz⟩ hy)).trans (hcollar c z hz)
  · intro y hy
    have hf (c : Fin 2) : F c y = y := by
      apply hoff c
      intro hm
      exact hy (mem_iUnion.mpr ⟨c, hm⟩)
    change F 1 (F 0 y) = y
    rw [hf 0, hf 1]
  · intro y
    exact (hopen 1 (F 0 y)).trans (hopen 0 y)
  · intro k hk y hy
    have hki (c : Fin 2) : k ≠ ι c := fun h => hk ⟨c, h.symm⟩
    change F 1 (F 0 y) = y
    rw [hother 0 k (hki 0) y hy, hother 1 k (hki 1) y hy]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
