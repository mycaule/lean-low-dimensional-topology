/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMatchedPantsAnalyticPieces

/-! The descended map retains the actual original component images and
the common full cuff trace map, rather than only an abstract quotient map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}

/-- The same map supplied by all closed-kernel squares sends each entire
original open pants component onto the corresponding target component. -/
theorem OriginalFNRealization.matchedMap_component_image
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (G : X → Y)
    (hsquare : ∀ a (x : closure (D.pants a).kernel),
      G ((D.pants a).projection x.val) = (E.pants a).projection (F a x.val))
    (a : Fin (2 * g - 2)) : G '' (D.component a).val = (E.component a).val := by
  apply subset_antisymm
  · rintro y ⟨x, hx, rfl⟩
    let p : (D.component a).val := ⟨x, hx⟩
    let z := (D.pants a).kernelEmbedding p
    have hz : z ∈ (D.pants a).kernel := (D.pants a).kernelEmbedding_mem p
    have hFz : F a z ∈ (E.pants a).kernel := (hK a) ▸ mem_image_of_mem (F a) hz
    have hproj : (D.pants a).projection z = x := (D.pants a).projection_kernelEmbedding p
    have hG : G x = (E.pants a).projection (F a z) := by
      rw [← hproj]
      exact hsquare a ⟨z, subset_closure hz⟩
    rw [hG]
    exact (E.pants a).projection_kernel_image.le ⟨F a z, hFz, rfl⟩
  · intro y hy
    let p : (E.component a).val := ⟨y, hy⟩
    let z := (E.pants a).kernelEmbedding p
    have hz : z ∈ (E.pants a).kernel := (E.pants a).kernelEmbedding_mem p
    have hz' : z ∈ F a '' (D.pants a).kernel := (hK a).symm ▸ hz
    obtain ⟨x, hx, hFx⟩ := hz'
    refine ⟨(D.pants a).projection x, (D.pants a).projection_kernel_image.le ⟨x, hx, rfl⟩, ?_⟩
    exact (hsquare a ⟨x, subset_closure hx⟩).trans
      ((congrArg (E.pants a).projection hFx).trans ((E.pants a).projection_kernelEmbedding p))

/-- On an actual global cuff, the descended map is the common whole
trace homeomorphism induced by its two separately indexed copies. -/
theorem OriginalFNRealization.matchedMap_cuff_value
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hmatch : ∀ j, D.copyCuffTraceComparison E F hlabel (j, 0) =
      D.copyCuffTraceComparison E F hlabel (j, 1))
    (G : X → Y)
    (hsquare : ∀ a (x : closure (D.pants a).kernel),
      G ((D.pants a).projection x.val) = (E.pants a).projection (F a x.val))
    (j : Fin (3 * g - 3)) (z : range (D.cuff j).curve) :
    G z.val = (D.copyCuffTraceComparison E F hlabel (j, 0) z).val := by
  obtain ⟨x, hx⟩ := D.completedCutProjection_surjective z.val
  have hs : G (D.completedCutProjection x) = D.completedComparisonProjection E F x :=
    hsquare x.1 x.2
  exact (congrArg G hx).symm.trans
    (hs.trans (D.completedComparisonProjection_on_matched_cuff E F hlabel hmatch j z x hx))

/-- Every complete original global cuff is sent onto its prescribed
complete target cuff, using the same descended map. -/
theorem OriginalFNRealization.matchedMap_cuff_image
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hmatch : ∀ j, D.copyCuffTraceComparison E F hlabel (j, 0) =
      D.copyCuffTraceComparison E F hlabel (j, 1))
    (G : X → Y)
    (hsquare : ∀ a (x : closure (D.pants a).kernel),
      G ((D.pants a).projection x.val) = (E.pants a).projection (F a x.val))
    (j : Fin (3 * g - 3)) : G '' range (D.cuff j).curve = range (E.cuff j).curve := by
  apply subset_antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [D.matchedMap_cuff_value E F hlabel hmatch G hsquare j ⟨x, hx⟩]
    exact (D.copyCuffTraceComparison E F hlabel (j, 0) ⟨x, hx⟩).property
  · intro y hy
    obtain ⟨x, hx⟩ := (D.copyCuffTraceComparison E F hlabel (j, 0)).surjective ⟨y, hy⟩
    exact ⟨x.val, x.property,
      (D.matchedMap_cuff_value E F hlabel hmatch G hsquare j x).trans (congrArg Subtype.val hx)⟩

end LowDimensionalTopology.Geometry.Teichmuller
