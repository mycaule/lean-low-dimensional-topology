/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.StandardClosedPantsReflection
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Atlas
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-! A labelled closed-pants comparison already supplied by an ambient
sphere embedding is a genuine chart on a neighbourhood of the whole
closed core. Invariance of domain is the existing credited Tau Ceti proof.
No ambient extension of an arbitrary closed-core map is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Retain the actual ambient comparison on a neighbourhood containing
the whole closed core, including both sides of every boundary curve. -/
theorem exists_closed_pants_ambient_chart
    {X : Type*} [TopologicalSpace X] (R : RiemannSurface X) (K : Set X)
    (E : closure K ≃ₜ pantsClosedPlanarRegion)
    (G : C(X, OnePoint ℂ)) (hG : IsEmbedding G)
    (hpoint : ∀ q : closure K, G q.val = ((E q).val : OnePoint ℂ)) :
    ∃ Φ : OpenPartialHomeomorph X ℂ,
      closure K ⊆ Φ.source ∧
      (∀ q : closure K, Φ q.val = (E q).val) ∧
      pantsClosedPlanarRegion ⊆ Φ.target ∧
      Φ.IsImage (closure K) pantsClosedPlanarRegion ∧
      Φ.IsImage (interior (closure K)) pantsPlanarRegion ∧
      ∀ x ∈ Φ.source, (Φ x : OnePoint ℂ) = G x := by
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
  have hg : IsOpenEmbedding G := G.continuous.isOpenEmbedding_of_injective
    (E := ℂ) (F := ℂ) hG.injective rfl
  let A := hg.toOpenPartialHomeomorph G
  let Φ := A.trans sphereFiniteChart
  have hsource : closure K ⊆ Φ.source := by
    intro q hq
    change q ∈ A.source ∧ A q ∈ sphereFiniteChart.source
    refine ⟨mem_univ _, ?_⟩
    change G q ∈ sphereFiniteChart.source
    rw [hpoint ⟨q, hq⟩, sphereFiniteChart_source]
    exact OnePoint.coe_ne_infty _
  have hΦ (q : closure K) : Φ q.val = (E q).val := by
    change sphereFiniteChart (G q.val) = _
    rw [hpoint, sphereFiniteChart_coe]
  have htarget : pantsClosedPlanarRegion ⊆ Φ.target := by
    intro z hz
    let q := E.symm ⟨z, hz⟩
    have hh := Φ.map_source (hsource q.property)
    rw [hΦ q] at hh
    simpa only [q, E.apply_symm_apply] using hh
  have himage : Φ.IsImage (closure K) pantsClosedPlanarRegion := by
    intro x hx
    constructor
    · intro hz
      let q := E.symm ⟨Φ x, hz⟩
      have he : Φ q.val = Φ x := by
        rw [hΦ q]
        exact congrArg Subtype.val (E.apply_symm_apply ⟨Φ x, hz⟩)
      exact Φ.injOn (hsource q.property) hx he ▸ q.property
    · intro hK
      rw [hΦ ⟨x, hK⟩]
      exact (E ⟨x, hK⟩).property
  refine ⟨Φ, hsource, hΦ, htarget, himage, ?_, ?_⟩
  · simpa only [interior_pantsClosedPlanarRegion] using himage.interior
  · intro x hx
    change (sphereFiniteChart (G x) : OnePoint ℂ) = G x
    exact sphereFiniteChart.left_inv hx.2

end LowDimensionalTopology.Geometry.Surfaces
