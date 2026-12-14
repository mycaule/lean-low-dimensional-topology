/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNLabelledClosedPants
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ClosedPantsAmbientChart
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPositiveClosedPantsEmbedding

/-! The actual original pants comparison extends to a genuine ambient
chart around its whole closed core. This retains the map already built
through the capped sphere and identifies the actual original interior,
with the same source pants model and every original cuff label. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- Every original reference piece has a labelled comparison defined
on a genuine ambient neighbourhood of its whole closed kernel. Both sides
of each cuff belong to that neighbourhood; the original inside is the
literal standard open pants. No ambient extension witness is an input. -/
theorem OriginalFNRealization.exists_labelled_closed_pants_ambient_chart
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) :
    ∃ (E : closure (D.pants a).kernel ≃ₜ pantsClosedPlanarRegion)
      (Φ : OpenPartialHomeomorph (D.pants a).Extension ℂ),
      closure (D.pants a).kernel ⊆ Φ.source ∧
      (∀ q : closure (D.pants a).kernel, Φ q.val = (E q).val) ∧
      pantsClosedPlanarRegion ⊆ Φ.target ∧
      Φ.IsImage (closure (D.pants a).kernel) pantsClosedPlanarRegion ∧
      Φ.IsImage (D.pants a).kernel pantsPlanarRegion ∧
      ∀ (i : Fin 3) (q : closure (D.pants a).kernel),
        q.val ∈ range ((D.pants a).cuff i).curve ↔ (E q).val ∈ pantsModelBoundaryCircle i := by
  obtain ⟨E, G, hG, hpoint, hlabel⟩ :=
    D.exists_labelled_closed_pants_ambient_embedding R hg hR a
  obtain ⟨Φ, hsource, hΦ, htarget, hclosed, hopen, _hglobal⟩ := exists_closed_pants_ambient_chart
    (D.pants a).riemannSurface (D.pants a).kernel E G hG hpoint
  let L := range (fun j => range (D.cuff j).curve)
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, he⟩ := D.decomposing.exists_geodesic hC
    exact ⟨q, he⟩
  have hreg := M.geodesicComplement_kernel_regular L (finite_range _) hgeo
    (D.component a).val (D.component a).property (D.pants a).seed
  have hreg' : interior (closure (D.pants a).kernel) = (D.pants a).kernel := hreg
  rw [hreg'] at hopen
  exact ⟨E, Φ, hsource, hΦ, htarget, hclosed, hopen, hlabel⟩

/-- The actual whole neighbourhood comparison can simultaneously be
chosen positive for the original complex homological orientation. The
same sphere embedding supplies its entire ambient commuting square. -/
theorem OriginalFNRealization.exists_positive_labelled_pants_ambient_chart
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) :
    let := (D.pants a).riemannSurface.t2Space
    let := (D.pants a).riemannSurface.toRiemannAtlas.toChartedSpace
    let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
    ∃ (E : closure (D.pants a).kernel ≃ₜ pantsClosedPlanarRegion)
      (Φ : OpenPartialHomeomorph (D.pants a).Extension ℂ)
      (G : C((D.pants a).Extension, OnePoint ℂ)) (hG : IsOpenEmbedding G),
      closure (D.pants a).kernel ⊆ Φ.source ∧
      (∀ q : closure (D.pants a).kernel, Φ q.val = (E q).val) ∧
      pantsClosedPlanarRegion ⊆ Φ.target ∧
      Φ.IsImage (closure (D.pants a).kernel) pantsClosedPlanarRegion ∧
      Φ.IsImage (D.pants a).kernel pantsPlanarRegion ∧
      (∀ x ∈ Φ.source, (Φ x : OnePoint ℂ) = G x) ∧
      sphereRiemannSurface.complexHomologicalOrientation.comap hG =
        (D.pants a).riemannSurface.complexHomologicalOrientation ∧
      ∀ (i : Fin 3) (q : closure (D.pants a).kernel),
        q.val ∈ range ((D.pants a).cuff i).curve ↔ (E q).val ∈ pantsModelBoundaryCircle i := by
  let := (D.pants a).riemannSurface.t2Space
  let := (D.pants a).riemannSurface.toRiemannAtlas.toChartedSpace
  let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
  obtain ⟨E₀, G₀, hG₀, hpoint, hlabel⟩ :=
    D.exists_labelled_closed_pants_ambient_embedding R hg hR a
  obtain ⟨E, Φ, G, hG, he, hs, hΦ, ht, hcl, hopen, hglobal, hpos⟩ :=
    exists_positive_closed_pants_ambient_chart (D.pants a).riemannSurface
      (D.pants a).kernel E₀ G₀ hG₀ hpoint
  let L := range (fun j => range (D.cuff j).curve)
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, hh⟩ := D.decomposing.exists_geodesic hC
    exact ⟨q, hh⟩
  have hreg : interior (closure (D.pants a).kernel) = (D.pants a).kernel :=
    M.geodesicComplement_kernel_regular L (finite_range _) hgeo
      (D.component a).val (D.component a).property (D.pants a).seed
  rw [hreg] at hopen
  exact ⟨E, Φ, G, hG, hs, hΦ, ht, hcl, hopen, hglobal, hpos,
    fun i q => (hlabel i q).trans (he i q).symm⟩

end LowDimensionalTopology.Geometry.Teichmuller
