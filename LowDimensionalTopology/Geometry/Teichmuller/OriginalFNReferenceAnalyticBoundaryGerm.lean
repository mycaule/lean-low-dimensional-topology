/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceFiniteQuotient
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMatchedPantsAnalyticPieces
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLifting

/-! The actual original cuff pairing has analytic ambient germs obtained
from the SAME two original projections. Equal lengths do not replace the
original boundary identification. The source, point, whole projection
square and local agreement with the actual boundary map are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}

/-- The actual specified intrinsic projection is locally a homeomorphism
on its entire original ambient extension. -/
theorem OriginalFNIntrinsicPants.projection_isLocalHomeomorph
    {C : Set X} {q : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C q) : IsLocalHomeomorph P.projection := by
  have he : (P.projection : P.Extension → X) = pantsNielsenExtensionProjection M C P.seed :=
    funext P.projection_eq_canonical
  rw [he]
  exact pantsNielsenExtensionProjection_isLocalHomeomorph M C P.seed

/-- Around every actual paired point, the original boundary pairing is
the restriction of an analytic ambient partial homeomorphism commuting
with both original projections. This includes self-glued pants. -/
theorem OriginalFNRealization.exists_reference_analytic_boundary_germ
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (z : range ((D.pants (inc.copy (j, 0)).1).cuff (inc.copy (j, 0)).2).curve) :
    ∃ E : OpenPartialHomeomorph (D.pants (inc.copy (j, 0)).1).Extension
        (D.pants (inc.copy (j, 1)).1).Extension,
      z.val ∈ E.source ∧ E z.val = (D.referenceCuffBoundaryMap j z).val ∧
      (∀ x ∈ E.source, (D.pants (inc.copy (j, 1)).1).projection (E x) =
        (D.pants (inc.copy (j, 0)).1).projection x) ∧
      RiemannAnalyticMap
        ((D.pants (inc.copy (j, 0)).1).riemannSurface.toRiemannAtlas.liftLocalHomeomorph
          (Subtype.val : E.source → _) E.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        (D.pants (inc.copy (j, 1)).1).riemannSurface.toRiemannAtlas
        (fun x : E.source => E x.val) ∧
      (∀ᶠ w in 𝓝 z, w.val ∈ E.source ∧ E w.val = (D.referenceCuffBoundaryMap j w).val) := by
  let P := D.pants (inc.copy (j, 0)).1
  let Q := D.pants (inc.copy (j, 1)).1
  let H := D.referenceCuffBoundaryMap j
  let p := P.projection_isLocalHomeomorph
  let q := Q.projection_isLocalHomeomorph
  let l := p.localInverseAt z.val
  let r := q.localInverseAt (H z).val
  let E := l.symm.trans r
  have hproj (w) : Q.projection (H w).val = P.projection w.val :=
    D.referenceCuffBoundaryMap_projection j w
  have hez : z.val ∈ E.source := by
    change z.val ∈ l.target ∧ l.symm z.val ∈ r.source
    refine ⟨p.self_mem_localInverseAt_target, ?_⟩
    rw [show l.symm z.val = P.projection z.val from congrFun (p.localInverseAt_symm _) _]
    rw [← hproj z]
    exact q.apply_self_mem_localInverseAt_source
  have hepoint : E z.val = (H z).val := by
    change r (l.symm z.val) = _
    rw [show l.symm z.val = P.projection z.val from congrFun (p.localInverseAt_symm _) _]
    rw [← hproj z]
    exact q.localInverseAt_apply_self
  have hsquare (x) (hx : x ∈ E.source) : Q.projection (E x) = P.projection x := by
    change x ∈ l.target ∧ l.symm x ∈ r.source at hx
    change Q.projection (r (l.symm x)) = _
    rw [q.apply_localInverseAt_of_mem hx.2]
    exact congrFun (p.localInverseAt_symm _) x
  refine ⟨E, hez, hepoint, hsquare, ?_, ?_⟩
  · apply RiemannAnalyticMap.of_comp_localHomeomorph Q.projection_analytic q
      E.isOpenEmbedding_restrict.continuous
    have hf : Q.projection ∘ (fun x : E.source => E x.val) =
        (fun x : E.source => P.projection x.val) := funext fun x => hsquare x.val x.property
    change RiemannAnalyticMap _ _ (Q.projection ∘ (fun x : E.source => E x.val))
    rw [hf]
    exact P.projection_analytic.comp
      (P.riemannSurface.toRiemannAtlas.liftLocalHomeomorph_projection_analytic _ _)
  · have hnear : ∀ᶠ w in 𝓝 z, w.val ∈ E.source ∧ (H w).val ∈ r.target := by
      exact (continuous_subtype_val.tendsto z).eventually (E.open_source.mem_nhds hez) |>.and
        ((continuous_subtype_val.comp H.continuous).tendsto z |>.eventually
          (r.open_target.mem_nhds q.self_mem_localInverseAt_target))
    filter_upwards [hnear] with w hw
    refine ⟨hw.1, q.injOn_localInverseAt_target ?_ hw.2 ?_⟩
    · exact (E.map_source hw.1).1
    · exact (hsquare w.val hw.1).trans (hproj w).symm

end LowDimensionalTopology.Geometry.Teichmuller
