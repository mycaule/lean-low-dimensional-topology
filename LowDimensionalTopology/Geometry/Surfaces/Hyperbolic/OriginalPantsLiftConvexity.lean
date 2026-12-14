module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.Transversals
public import LowDimensionalTopology.Geometry.Fuchsian.Signature.Realization.SignatureCutWallChamber

/-! The actual chosen lift of an arbitrary original geodesic pair of pants
is a genuine hyperbolically convex chamber of its complete lifted boundary lines. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- An open set and the complement of its frontier have the same component
through every point of that open set. -/
theorem connectedComponentIn_open_eq_compl_frontier
    {Y : Type*} [TopologicalSpace Y] {V : Set Y} (hV : IsOpen V)
    {y : Y} (hy : y ∈ V) :
    connectedComponentIn V y = connectedComponentIn (frontier V)ᶜ y := by
  have hVF : V ⊆ (frontier V)ᶜ := by
    intro z hz hf
    rw [hV.frontier_eq] at hf
    exact hf.2 hz
  apply subset_antisymm (connectedComponentIn_mono y hVF)
  have hsub : connectedComponentIn (frontier V)ᶜ y ⊆ V ∪ (closure V)ᶜ := by
    intro z hz
    by_cases hv : z ∈ V
    · exact Or.inl hv
    · right
      intro hc
      apply connectedComponentIn_subset (frontier V)ᶜ y hz
      rw [hV.frontier_eq]
      exact ⟨hc, hv⟩
  have hinside : connectedComponentIn (frontier V)ᶜ y ⊆ V := by
    rcases IsPreconnected.subset_or_subset hV isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hsub
      isPreconnected_connectedComponentIn with h | h
    · exact h
    · exact False.elim (h (mem_connectedComponentIn (hVF hy)) (subset_closure hy))
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (hVF hy)) hinside

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X)

/-- The actual boundary inverse image is a union of whole geodesic lines.
Each line is obtained from the original full-period cuff axis by an actual
deck matrix of the same original covering. -/
theorem IsHyperbolicPairOfPants.halfPlane_frontier_eq_line_union
    (hP : IsHyperbolicPairOfPants M P) :
    M.halfPlaneCover ⁻¹' frontier P =
      ⋃ L ∈ {L : HalfPlaneLine | L.carrier ⊆ M.halfPlaneCover ⁻¹' frontier P}, L.carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  apply subset_antisymm
  · intro u hu
    obtain ⟨q, A, hA, ht, hq, _hdeck, _hcov, haxis, _hlen, _htrace⟩ :=
      hP.boundary_component_actual_geodesic hu
    have huq : M.halfPlaneCover u ∈ range q.curve := by
      rw [hq]
      exact mem_connectedComponentIn hu
    rw [haxis] at huq
    obtain ⟨v, hv, hvu⟩ := huq
    obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v u).mp hvu
    let L := (hHyperbolicAxis A hA ht).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ g)
    have hL : L.carrier = (g • · : ℍ → ℍ) '' (hHyperbolicAxis A hA ht).carrier :=
      (hHyperbolicAxis A hA ht).realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ g)
    refine mem_iUnion₂.mpr ⟨L, ?_, ?_⟩
    · intro w hw
      rw [hL] at hw
      obtain ⟨v', hv', rfl⟩ := hw
      change M.halfPlaneCover (g • v') ∈ frontier P
      rw [(hΓ g).mp hg]
      apply connectedComponentIn_subset (frontier P) (M.halfPlaneCover u)
      rw [← hq, haxis]
      exact ⟨v', hv', rfl⟩
    · rw [hL]
      exact ⟨v, hv, hgv⟩
  · intro u hu
    obtain ⟨L, hL, huL⟩ := mem_iUnion₂.mp hu
    exact hL huL

/-- Every chosen actual half-plane lift of the original pants is a convex
chamber. Convexity is derived from its original boundary, not an extra input. -/
theorem IsHyperbolicPairOfPants.halfPlane_component_hConvex
    (hP : IsHyperbolicPairOfPants M P) (z : M.halfPlaneCover ⁻¹' P) :
    HConvex (connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val) := by
  let W := {L : HalfPlaneLine | L.carrier ⊆ M.halfPlaneCover ⁻¹' frontier P}
  have hV : IsOpen (M.halfPlaneCover ⁻¹' P) := hP.1.preimage M.halfPlaneCover_covering.continuous
  have hwall : (⋃ L ∈ W, L.carrier) = frontier (M.halfPlaneCover ⁻¹' P) :=
    (hP.halfPlane_frontier_eq_line_union M P).symm.trans
      (M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
        M.halfPlaneCover_covering.continuous P)
  rw [connectedComponentIn_open_eq_compl_frontier hV z.property, ← hwall]
  apply signatureCutWallChamber_hConvex W z.val
  rw [hwall, hV.frontier_eq]
  exact fun h => h.2 z.property

/-- The exact disk component used in the original chosen-lift extension
is genuinely convex in the native disk metric as well. -/
theorem IsHyperbolicPairOfPants.disc_component_convex
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P) :
    DiscHConvex (discFiniteHomeomorph ''
      connectedComponentIn (M.discCover ⁻¹' P) z.val) := by
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let y : M.halfPlaneCover ⁻¹' P := ⟨E.symm z.val, by
    change M.discCover (E (E.symm z.val)) ∈ P
    rw [E.apply_symm_apply]
    exact z.property⟩
  have himage : E '' (M.halfPlaneCover ⁻¹' P) = M.discCover ⁻¹' P := by
    change E '' (E ⁻¹' (M.discCover ⁻¹' P)) = M.discCover ⁻¹' P
    exact E.image_preimage _
  have hcomponent : E '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) y.val =
      connectedComponentIn (M.discCover ⁻¹' P) z.val := by
    rw [E.image_connectedComponentIn y.property, himage]
    change connectedComponentIn (M.discCover ⁻¹' P) (E (E.symm z.val)) = _
    rw [E.apply_symm_apply]
  rw [← hcomponent]
  erw [image_image]
  have hmap : (fun w : ℍ => discFiniteHomeomorph (E w)) = halfPlaneToDisc := by
    funext w
    exact discFiniteHomeomorph.apply_symm_apply (halfPlaneToDisc w)
  rw [hmap]
  exact (hConvex_iff_cayley_discHConvex _).mp (hP.halfPlane_component_hConvex M P y)

end LowDimensionalTopology.Geometry.Surfaces
