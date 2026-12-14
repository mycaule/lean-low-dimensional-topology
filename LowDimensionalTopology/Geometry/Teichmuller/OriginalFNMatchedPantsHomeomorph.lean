/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCompletedCutComparison

/-! Equal actual cuff-copy comparisons descend the specified whole pants
maps to a homeomorphism of the unchanged original closed surfaces. Both
directions of the actual projection fiber relation are proved internally. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}

set_option maxHeartbeats 800000 in
/-- Matching the actual boundary-copy maps preserves and reflects the
entire completed-cut fiber relation. Interior fibers use the actual
component census; boundary fibers use the injective global cuff maps. -/
theorem OriginalFNRealization.completedComparisonProjection_fiber_iff
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hmatch : ∀ j, D.copyCuffTraceComparison E F hlabel (j, 0) =
      D.copyCuffTraceComparison E F hlabel (j, 1))
    (x y : D.CompletedCut) :
    D.completedCutProjection x = D.completedCutProjection y ↔
      D.completedComparisonProjection E F x = D.completedComparisonProjection E F y := by
  constructor
  · exact D.completedComparisonProjection_factors E F hlabel hmatch x y
  · intro hxy
    by_cases hx : D.completedCutProjection x ∉ ⋃₀ range (fun j => range (D.cuff j).curve)
    · let H := D.completedCutComparison E F hK
      have hx' := (D.completedComparisonProjection_off_cut_iff E F hK x).mpr hx
      have he : H x = H y := E.completedCutProjection_injective_off_cut (H x) (H y) hx' hxy
      exact congrArg D.completedCutProjection (H.injective he)
    · have hxcut : D.completedCutProjection x ∈ ⋃₀ range (fun j => range (D.cuff j).curve) :=
        Classical.not_not.mp hx
      have hxcut' : D.completedComparisonProjection E F x ∈
          ⋃₀ range (fun j => range (E.cuff j).curve) := by
        by_contra hn
        exact (D.completedComparisonProjection_off_cut_iff E F hK x).mp hn hxcut
      have hycut : D.completedCutProjection y ∈ ⋃₀ range (fun j => range (D.cuff j).curve) := by
        by_contra hn
        exact (D.completedComparisonProjection_off_cut_iff E F hK y).mpr hn (hxy ▸ hxcut')
      obtain ⟨C, ⟨j, rfl⟩, hxj⟩ := mem_sUnion.mp hxcut
      obtain ⟨U, ⟨k, rfl⟩, hyk⟩ := mem_sUnion.mp hycut
      let z : range (D.cuff j).curve := ⟨D.completedCutProjection x, hxj⟩
      let w : range (D.cuff k).curve := ⟨D.completedCutProjection y, hyk⟩
      have hz := D.completedComparisonProjection_on_matched_cuff E F hlabel hmatch j z x rfl
      have hw := D.completedComparisonProjection_on_matched_cuff E F hlabel hmatch k w y rfl
      have hvalue : (D.copyCuffTraceComparison E F hlabel (j, 0) z).val =
          (D.copyCuffTraceComparison E F hlabel (k, 0) w).val := hz.symm.trans (hxy.trans hw)
      have hjk : j = k := by
        by_contra hn
        have hd := E.decomposing.1.2 (mem_range_self j) (mem_range_self k)
          (fun h => hn (E.distinct h))
        exact disjoint_left.mp hd
          (D.copyCuffTraceComparison E F hlabel (j, 0) z).property
          (hvalue.symm ▸ (D.copyCuffTraceComparison E F hlabel (k, 0) w).property)
      cases hjk
      have he : z = w := (D.copyCuffTraceComparison E F hlabel (j, 0)).injective (Subtype.ext hvalue)
      exact congrArg Subtype.val he

set_option backward.isDefEq.respectTransparency false in
/-- The actual target projection after the completed-piece homeomorphism
is a genuine quotient map onto the unchanged target surface. -/
theorem OriginalFNRealization.completedComparisonProjection_isQuotientMap
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel) :
    IsQuotientMap (D.completedComparisonProjection E F) := by
  have he : D.completedComparisonProjection E F =
      E.completedCutProjection.comp (ContinuousMap.ofClass (D.completedCutComparison E F hK)) := rfl
  rw [he]
  exact E.completedCutProjection_isQuotientMap.comp (D.completedCutComparison E F hK).isQuotientMap

set_option backward.isDefEq.respectTransparency false in
/-- The given pants maps descend to an actual homeomorphism of the two
original closed surfaces. Every original closed-kernel projection square
is retained, with no marking-homotopy assertion. -/
theorem OriginalFNRealization.exists_homeomorph_of_matched_pants
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hmatch : ∀ j, D.copyCuffTraceComparison E F hlabel (j, 0) =
      D.copyCuffTraceComparison E F hlabel (j, 1)) :
    ∃ G : X ≃ₜ Y, ∀ a (x : closure (D.pants a).kernel),
      G ((D.pants a).projection x.val) = (E.pants a).projection (F a x.val) := by
  let hp := D.completedCutProjection_isQuotientMap
  let hq := D.completedComparisonProjection_isQuotientMap E F hK
  let Q : Quotient (Setoid.ker D.completedCutProjection) ≃ₜ
      Quotient (Setoid.ker (D.completedComparisonProjection E F)) :=
    Homeomorph.Quotient.congrRight (D.completedComparisonProjection_fiber_iff E F hK hlabel hmatch)
  let G := hp.homeomorph.symm.trans (Q.trans hq.homeomorph)
  refine ⟨G, fun a x => ?_⟩
  let p : D.CompletedCut := ⟨a, x⟩
  change hq.homeomorph (Q (hp.homeomorph.symm (D.completedCutProjection p))) =
    D.completedComparisonProjection E F p
  rw [← show hp.homeomorph (Quotient.mk _ p) = D.completedCutProjection p from rfl,
    hp.homeomorph.symm_apply_apply]
  rfl

end LowDimensionalTopology.Geometry.Teichmuller
