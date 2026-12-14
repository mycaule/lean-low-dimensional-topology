/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAmbientPantsComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnnularAmbientComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceStrongSeamSides

/-! Shared local inputs for marking the actual finite pants quotient.
These predicates retain the original boundary labels, the whole positive
ambient comparison, and both strong side laws of the actual seam map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- A labelled standard pants comparison on a neighbourhood of the whole
closed core, positive for the original complex homological orientation. -/
def OriginalPositivePantsComparison
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (U : Set X) (C : Fin 3 → Set X) : Prop :=
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
  ∃ (e : closure U ≃ₜ pantsClosedPlanarRegion)
    (Φ : OpenPartialHomeomorph X ℂ)
    (G : C(X, OnePoint ℂ)) (hG : IsOpenEmbedding G),
    closure U ⊆ Φ.source ∧
    (∀ q : closure U, Φ q.val = (e q).val) ∧
    pantsClosedPlanarRegion ⊆ Φ.target ∧
    Φ.IsImage (closure U) pantsClosedPlanarRegion ∧
    Φ.IsImage U pantsPlanarRegion ∧
    (∀ x ∈ Φ.source, (Φ x : OnePoint ℂ) = G x) ∧
    sphereRiemannSurface.complexHomologicalOrientation.comap hG =
      R.complexHomologicalOrientation ∧
    ∀ (i : Fin 3) (q : closure U),
      q.val ∈ C i ↔ (e q).val ∈ pantsModelBoundaryCircle i

/-- Every point of the specified boundary homeomorphism has an actual
analytic ambient germ with the two strong interior/exterior side laws. -/
def OriginalAnalyticSeamGerms
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : RiemannSurface X) (S : RiemannSurface Y)
    (U : Set X) (V : Set Y) (A : Set X) (B : Set Y) (H : A ≃ₜ B) : Prop :=
  ∀ z : A, ∃ E : OpenPartialHomeomorph X Y,
    z.val ∈ E.source ∧ E z.val = (H z).val ∧
    RiemannAnalyticMap
      (R.toRiemannAtlas.liftLocalHomeomorph (Subtype.val : E.source → X)
        E.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      S.toRiemannAtlas (fun x : E.source => E x.val) ∧
    (∀ᶠ w in 𝓝 z, w.val ∈ E.source ∧ E w.val = (H w).val) ∧
    (∀ᶠ x in 𝓝 z.val,
      (x ∈ U ↔ E x ∉ closure V) ∧
      (x ∉ closure U ↔ E x ∈ V))

/-- The original reference pieces satisfy the shared positive comparison
predicate, with their original intrinsic cuff labels. -/
theorem OriginalFNRealization.reference_positive_pants_comparison
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) :
    OriginalPositivePantsComparison (D.pants a).riemannSurface
      (D.pants a).kernel (fun i => range ((D.pants a).cuff i).curve) :=
  D.exists_positive_labelled_pants_ambient_chart R hg hR a

/-- The original reference boundary pairing satisfies the shared strong
analytic germ predicate; the ambient projection square can be forgotten. -/
theorem OriginalFNRealization.reference_analytic_seam_germs
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) :
    OriginalAnalyticSeamGerms
      (D.pants (inc.copy (j, 0)).1).riemannSurface
      (D.pants (inc.copy (j, 1)).1).riemannSurface
      (D.pants (inc.copy (j, 0)).1).kernel
      (D.pants (inc.copy (j, 1)).1).kernel
      (range ((D.pants (inc.copy (j, 0)).1).cuff (inc.copy (j, 0)).2).curve)
      (range ((D.pants (inc.copy (j, 1)).1).cuff (inc.copy (j, 1)).2).curve)
      (D.referenceCuffBoundaryMap j) := by
  intro z
  obtain ⟨E, hz, hp, _hsquare, ha, hb, hside⟩ :=
    D.exists_reference_analytic_strong_boundary_germ j z
  exact ⟨E, hz, hp, ha, hb, hside⟩

end LowDimensionalTopology.Geometry.Teichmuller
