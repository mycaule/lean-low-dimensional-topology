/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsSimpleCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNoncompactGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsEndGeodesicObstruction

/-! A genuine original hyperbolic pair of pants contains no original simple
closed geodesic. The circle classification and both alternatives are proved
in the same actual pants; maximality of a geodesic family is not assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- If an actual simple original geodesic lies in a region homeomorphic to the
standard pants, its entire free class has a representative in one actual end
patch of that same homeomorphism. -/
theorem OriginalClosedGeodesic.exists_end_representative_of_pants_subset
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (P : Set X) (e : P ≃ₜ pantsPlanarRegion) (hsub : range q.curve ⊆ P) :
    ∃ (i : Fin 3) (β : C(Circle, P)),
      (∀ z, e (β z) ∈ ![pantsOuterPatch, pantsLeftPatch, pantsRightPatch] i) ∧
      LiZhongQC.FreelyHomotopic
        (circleRepresentativeLoop ((ContinuousMap.subtypeVal P).comp β)) q.toLoop := by
  obtain ⟨c, hctrace, hcfree⟩ := q.exists_essentialSimpleCircle_general hq
  have hcP (z : Circle) : c.val z ∈ P :=
    hsub (hctrace ▸ mem_range_self z)
  let cP : C(Circle, P) := ⟨fun z => ⟨c.val z, hcP z⟩, c.val.continuous.subtype_mk _⟩
  let f : C(Circle, pantsPlanarRegion) := ⟨fun z => e (cP z), e.continuous.comp cP.continuous⟩
  have hf : Function.Injective f := fun x y h =>
    c.property.1 (congrArg Subtype.val (e.injective h))
  let a : C(pantsPlanarRegion, X) :=
    (ContinuousMap.subtypeVal P).comp ⟨e.symm, e.symm.continuous⟩
  have haf : a.comp f = c.val := by
    ext z
    exact congrArg Subtype.val (e.symm_apply_apply (cP z))
  rcases pantsPlanarRegion_simple_circle_null_or_end f hf with hnull | ⟨i, g, hfg, hg⟩
  · have hn := hnull.comp_right a
    rw [haf] at hn
    exact (c.property.2 hn).elim
  · let β : C(Circle, P) := ⟨fun z => e.symm (g z), e.symm.continuous.comp g.continuous⟩
    have hβ (z : Circle) : e (β z) ∈ ![pantsOuterPatch, pantsLeftPatch, pantsRightPatch] i := by
      change e (e.symm (g z)) ∈ _
      rw [e.apply_symm_apply]
      exact hg z
    have hβc : ((ContinuousMap.subtypeVal P).comp β).Homotopic c.val := by
      have hh := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl a) hfg
      rw [haf] at hh
      exact hh.symm
    exact ⟨i, β, hβ, LiZhongQC.s30b_fh_trans (circleRepresentativeLoop_homotopic hβc) hcfree⟩

/-- No actual simple original closed geodesic lies inside an actual hyperbolic
pair of pants, on an arbitrary original complete hyperbolic quotient. -/
theorem IsHyperbolicPairOfPants.not_simple_closed_geodesic_subset
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsHyperbolicPairOfPants M P)
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ¬ range q.curve ⊆ P := by
  intro hsub
  let e : P ≃ₜ pantsPlanarRegion := hP.2.2.1.some
  obtain ⟨i, β, hβ, hfree⟩ := q.exists_end_representative_of_pants_subset hq P e hsub
  exact IsHyperbolicPairOfPants.not_simple_geodesic_interior_of_end_representative
    M P hP e q hq hsub β i hβ hfree

end LowDimensionalTopology.Geometry.Surfaces
