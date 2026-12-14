/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularWholePieceBookCharts
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularOtherCuffStraightness

/-! Actual boundary restrictions of the same completed source correction.
No extension of the intrinsic projection to an ambient homeomorphism is
assumed. Inactive original cuff labels are fixed pointwise because their
entire global trace misses the actual compact angular support. -/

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

/-- Every literal intrinsic cuff lies in the same completed kernel. -/
theorem intrinsic_cuff_subset_closed_kernel
    (P : OriginalFNIntrinsicPants M C global) (i : Fin 3) :
    range (P.cuff i).curve ⊆ closure P.kernel := by
  intro x hx
  apply frontier_subset_closure
  rw [P.frontier_eq_iUnion_cuff]
  exact mem_iUnion.mpr ⟨i, hx⟩

/-- The actual completed map followed by the original intrinsic projection
and the actual marking, restricted to the unchanged full cuff trace. -/
def correctedCuffTraceMap (P : OriginalFNIntrinsicPants M C global)
    (H : closure P.kernel ≃ₜ closure P.kernel) (m : X ≃ₜ Y) (i : Fin 3) :
    C(range (P.cuff i).curve, Y) :=
  ⟨fun x => m (P.projection (H ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩).val),
    m.continuous.comp (P.projection.continuous.comp
      (continuous_subtype_val.comp (H.continuous.comp
        (continuous_subtype_val.subtype_mk _))))⟩

/-- Injectivity of the trace map uses only the original cuff projection
homeomorphism and actual preservation of that SAME intrinsic cuff. -/
theorem correctedCuffTraceMap_injective
    (P : OriginalFNIntrinsicPants M C global)
    (H : closure P.kernel ≃ₜ closure P.kernel) (m : X ≃ₜ Y) (i : Fin 3)
    (hpres : ∀ x : range (P.cuff i).curve,
      (H ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩).val ∈ range (P.cuff i).curve) :
    Function.Injective (correctedCuffTraceMap P H m i) := by
  intro x y hxy
  have he : P.projection (H ⟨x.val, intrinsic_cuff_subset_closed_kernel P i x.property⟩).val =
      P.projection (H ⟨y.val, intrinsic_cuff_subset_closed_kernel P i y.property⟩).val := m.injective hxy
  have hm : P.cuffMap i ⟨_, hpres x⟩ = P.cuffMap i ⟨_, hpres y⟩ := by
    apply Subtype.ext
    simpa only [P.cuffMap_val] using he
  have hh := congrArg Subtype.val ((P.cuffMap i).injective hm)
  apply Subtype.ext
  exact congrArg (fun z : closure P.kernel => z.val) (H.injective (Subtype.ext hh))

set_option backward.isDefEq.respectTransparency false in
/-- The whole actual angular support misses every inactive global cuff,
including the projection of every point on the corresponding local cuff. -/
theorem OriginalFNRealization.inactive_cuff_avoids_angular_support
    {g : ℕ} {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (a : Fin (2 * g - 2)) (i : Fin 3) (hi : (inc.copy.symm (a, i)).1 ≠ j)
    (x : range ((D.pants a).cuff i).curve) :
    (D.pants a).projection x.val ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      closedCanonicalSlopeBand s := by
  let k := (inc.copy.symm (a, i)).1
  have hdis : Disjoint (range (D.cuff j).curve) (range (D.cuff k).curve) :=
    D.decomposing.pairwise_disjoint (mem_range_self j) (mem_range_self k)
      (fun h => hi (D.distinct h).symm)
  have hc := originalCuff_compact_support_disjoint_other_cuff (D.cuff j) (D.cuff k)
    (D.simple j) (D.simple k) hdis hp A Q s hs hAΓ hcov hQA
  have hx := ((D.pants a).cuffMap i x).property
  rw [(D.pants a).cuffMap_val i x] at hx
  exact fun h => disjoint_left.mp hc h hx

/-- Thus the actual completed correction is pointwise identity on every
inactive cuff; this is derived from its genuine global-support property. -/
theorem OriginalFNRealization.completed_correction_fixes_inactive_cuff
    {g : ℕ} {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (a : Fin (2 * g - 2)) (H : closure (D.pants a).kernel ≃ₜ closure (D.pants a).kernel)
    (hoff : ∀ y, (D.pants a).projection y.val ∉
      LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s → H y = y)
    (i : Fin 3) (hi : (inc.copy.symm (a, i)).1 ≠ j)
    (x : range ((D.pants a).cuff i).curve) :
    H ⟨x.val, intrinsic_cuff_subset_closed_kernel (D.pants a) i x.property⟩ =
      ⟨x.val, intrinsic_cuff_subset_closed_kernel (D.pants a) i x.property⟩ :=
  hoff _ (OriginalFNRealization.inactive_cuff_avoids_angular_support D j hp A Q s hs hAΓ hcov hQA a i hi x)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
