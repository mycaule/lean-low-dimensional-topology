module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicRegionCoreContainment
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicRegionOffCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalOrdinaryBoundaryArea
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.NativeHalfPlaneComponents
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtension

/-!
# The original finite-area geodesic region is the same-group closed core

Every point outside the closed Nielsen core lies on the strict discarded
side of an actual complementary ideal arc. This connected half-plane lies
in the same off-core component. A small wandering neighborhood at a point
of that ordinary arc supplies infinite actual quotient area there. The
original finite-area hypothesis excludes retaining any such component.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology MeasureTheory
open scoped UpperHalfPlane ENNReal RealInnerProductSpace

namespace LowDimensionalTopology.Geometry.Surfaces

open DiscreteGroups Fuchsian Hyperbolic Mobius

private theorem nielsen_cut_polynomial_neg_iff (n : ℂ) (t : ℝ) (z : ℍ) :
    nielsenHalfPlaneCutPolynomial n t z.re z.im < 0 ↔
      t < inner ℝ n (halfPlaneKleinCoordinate z) := by
  have h := nielsen_halfPlane_klein_cut_iff (-n) (-t) z
  have he : nielsenHalfPlaneCutPolynomial (-n) (-t) z.re z.im =
      -nielsenHalfPlaneCutPolynomial n t z.re z.im := by
    simp only [nielsenHalfPlaneCutPolynomial, Complex.neg_re, Complex.neg_im]
    ring
  rw [inner_neg_left, neg_lt_neg_iff, he, neg_pos] at h
  exact h.symm

variable {Y : Type} [TopologicalSpace Y] {RY : RiemannSurface Y}

/-- Every genuine off-core component has infinite area in the same original
quotient, already for an arbitrary non-elementary original group. -/
theorem HyperbolicSurfaceModel.offCoreComponent_area_eq_top
    (M : HyperbolicSurfaceModel RY) (hNE : IsNonElementary M.group)
    (x : extendedUnitDisc)
    (hxC : x ∉ closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE)) :
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    M.areaMeasure (M.discCover '' connectedComponentIn
      (closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE))ᶜ x) = ⊤ := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let P := originalHyperbolicDiscGroup M
  let q := P.asFuchsianDisc.nielsenArcNormalizer hNE
  let E := nielsenHalfPlaneChart P hNE
  let K := Action.Actions.subgroupConjugate q M.group
  let A := nielsenHalfPlaneRealSet (mobiusLimitSet K)
  have hq : q.val '' P.asFuchsianDisc.carrier = openHalfPlaneSet :=
    P.asFuchsianDisc.nielsenArcNormalizer_image hNE
  have hxN : E x ∉ nielsenRealArcRegion A := by
    rw [← nielsenHalfPlaneChart_core_image P hNE]
    exact fun h => hxC (subset_closure (E.injective.mem_set_image.mp h))
  change ¬ ∀ G : NielsenHalfPlaneGap,
    G.carrier ∈ Auxiliary.Topology.nielsenRealGapFamily A → E x ∈ G.keptSide at hxN
  push Not at hxN
  obtain ⟨G, hG, hxG⟩ := hxN
  obtain ⟨L, hGL⟩ := nielsenGap_original_native_line P hNE G
  have hL : L ∈ nielsenBoundaryDiscLineFamily P hNE := ⟨G, hG, hGL⟩
  have hxLine : E x ∉ G.line.carrier := by
    intro hxLine
    have hxL : P.finiteCoordinate x ∈ L.carrier := by
      rw [← hGL]
      exact ⟨x, ⟨E x, hxLine, E.symm_apply_apply x⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ :=
      nielsenBoundaryDiscLineFamily_subset_frontier P hNE L hL hxL
    have he : y = x := P.finiteCoordinate.injective hyx
    exact hxC (he ▸ frontier_subset_closure hy)
  have hxgt : G.cutThreshold < inner ℝ G.cutNormal (halfPlaneKleinCoordinate (E x)) := by
    have hle : G.cutThreshold ≤ inner ℝ G.cutNormal (halfPlaneKleinCoordinate (E x)) :=
      le_of_not_gt (fun h => hxG ((G.cut_keptSide (E x)).mp h))
    exact lt_of_le_of_ne hle (fun he => hxLine ((G.cut_line_iff (E x)).mpr he.symm))
  let S : Set ℍ := {z | G.cutThreshold < inner ℝ G.cutNormal (halfPlaneKleinCoordinate z)}
  have hSpre : IsPreconnected S := by
    change IsPreconnected
      {z : ℍ | G.cutThreshold < inner ℝ G.cutNormal (halfPlaneKleinCoordinate z)}
    rw [← native_open_halfPlane_eq_gt G.line G.cutNormal G.cutThreshold
      G.cut_line_iff (E x) hxgt]
    exact isPreconnected_connectedComponentIn
  have hCcut : closure (fuchsianNielsenCore P hNE) ⊆
      {y | inner ℝ G.cutNormal (halfPlaneKleinCoordinate (E y)) ≤ G.cutThreshold} := by
    apply closure_minimal
    · intro y hy
      have hy' : E y ∈ nielsenRealArcRegion A := by
        rw [← nielsenHalfPlaneChart_core_image P hNE]
        exact mem_image_of_mem E hy
      exact ((G.cut_keptSide (E y)).mpr (hy' G hG)).le
    · exact isClosed_le
        (continuous_const.inner (isOpenEmbedding_halfPlaneKleinCoordinate.continuous.comp
          E.continuous)) continuous_const
  let T : Set extendedUnitDisc := E.symm '' S
  have hTcomp : T ⊆ connectedComponentIn (closure (fuchsianNielsenCore P hNE))ᶜ x := by
    apply (hSpre.image _ E.symm.continuous.continuousOn).subset_connectedComponentIn
      ⟨E x, hxgt, E.symm_apply_apply x⟩
    rintro _ ⟨z, hz, rfl⟩ hzC
    have hle := hCcut hzC
    change inner ℝ G.cutNormal (halfPlaneKleinCoordinate (E (E.symm z))) ≤ G.cutThreshold at hle
    rw [E.apply_symm_apply] at hle
    exact not_lt_of_ge hle hz
  obtain ⟨p, hpG⟩ := G.carrier_nonempty
  have hpA : p ∉ A := by
    obtain ⟨a, _ha, hGa⟩ := hG
    rw [hGa] at hpG
    exact connectedComponentIn_subset Aᶜ a hpG
  let p₀ := q.val.symm ((p : ℂ) : ExtendedComplex)
  have hpOrd : p₀ ∈ mobiusOrdinarySet M.group := by
    intro hpLim
    apply hpA
    change ((p : ℂ) : ExtendedComplex) ∈ mobiusLimitSet K
    rw [← nielsen_mobiusLimitSet_conjugation M.group q]
    exact ⟨p₀, hpLim, q.val.apply_symm_apply _⟩
  have hpFrontier : p₀ ∈ frontier P.asFuchsianDisc.carrier := by
    have hfrontier : q.val '' frontier P.asFuchsianDisc.carrier = frontier openHalfPlaneSet := by
      change (mobiusBoundaryHomeomorph q) '' frontier P.asFuchsianDisc.carrier = _
      rw [Homeomorph.image_frontier]
      exact congrArg frontier hq
    apply q.val.injective.mem_set_image.mp
    rw [show q.val p₀ = ((p : ℂ) : ExtendedComplex) from q.val.apply_symm_apply _, hfrontier,
      nielsen_openHalfPlane_frontier]
    exact Or.inr ⟨(p : ℂ), by simp, rfl⟩
  obtain ⟨N₀, hN₀, hpN₀, _hcl, hsep⟩ :=
    exists_invariant_disc_neighbourhood_disjoint_other_translates M.group hNE
      P.asFuchsianDisc.discrete p₀ hpOrd
  have hfree := ordinary_fuchsian_frontier_free P.asFuchsianDisc hNE p₀ hpFrontier hpOrd
  have hwand₀ : ∀ g : M.group, g ≠ 1 → Disjoint (g.val.val '' N₀) N₀ := by
    intro g hg
    exact (hsep g).2 (fun he => hg (hfree g he))
  let V : Set ℂ := {z | nielsenHalfPlaneCutPolynomial G.cutNormal G.cutThreshold z.re z.im < 0}
  have hV : IsOpen V := by
    apply isOpen_lt _ continuous_const
    unfold nielsenHalfPlaneCutPolynomial
    fun_prop
  let O : Set ExtendedComplex := ((↑) : ℂ → ExtendedComplex) '' V
  have hO : IsOpen O := OnePoint.isOpenMap_coe _ hV
  have hpO : ((p : ℂ) : ExtendedComplex) ∈ O := by
    refine ⟨(p : ℂ), ?_, rfl⟩
    change nielsenHalfPlaneCutPolynomial G.cutNormal G.cutThreshold p 0 < 0
    exact (G.cut_carrier p).mpr hpG
  let N : Set ExtendedComplex := N₀ ∩ q.val ⁻¹' O
  have hN : IsOpen N := hN₀.isOpen.inter (hO.preimage (mobiusBoundaryHomeomorph q).continuous)
  have hpN : p₀ ∈ N := ⟨hpN₀, by
    change q.val p₀ ∈ O
    rw [show q.val p₀ = ((p : ℂ) : ExtendedComplex) from q.val.apply_symm_apply _]
    exact hpO⟩
  have hwand : ∀ g : M.group, g ≠ 1 → Disjoint (g.val.val '' N) N := by
    intro g hg
    exact (hwand₀ g hg).mono (image_mono inter_subset_left) inter_subset_left
  have hNcomp : (Subtype.val ⁻¹' N : Set extendedUnitDisc) ⊆
      connectedComponentIn (closure (fuchsianNielsenCore P hNE))ᶜ x := by
    intro y hy
    apply hTcomp
    refine ⟨E y, ?_, E.symm_apply_apply y⟩
    apply (nielsen_cut_polynomial_neg_iff G.cutNormal G.cutThreshold (E y)).mp
    have hyO : halfPlaneBoundaryPoint (E y) ∈ O := by
      rw [show halfPlaneBoundaryPoint (E y) = q.val y.val from
        geometricHalfPlaneChart_extended P.asFuchsianDisc q hq y]
      exact hy.2
    obtain ⟨z, hz, hze⟩ := hyO
    have he : z = (E y : ℂ) := OnePoint.coe_injective hze
    change (E y : ℂ) ∈ V
    simpa only [he] using hz
  have harea := M.areaMeasure_wandering_boundary_neighborhood q hq N hN hwand p hpN
  exact top_unique (harea ▸ measure_mono (image_mono hNcomp))

/-- The actual original region equals the closed Nielsen core of its whole
original group, with the original finite-area hypothesis. -/
theorem OriginalGeodesicBoundaryRegion.eq_closedNielsenCore
    {M : HyperbolicSurfaceModel RY} (D : OriginalGeodesicBoundaryRegion M) :
    D.region = closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary) := by
  apply Set.Subset.antisymm _ D.closedNielsenCore_subset
  intro x hx
  by_contra hxC
  have hfinite := D.offCoreComponent_area_lt_top hx hxC
  have hinfinite := M.offCoreComponent_area_eq_top D.non_elementary x hxC
  rw [hinfinite] at hfinite
  exact lt_irrefl _ hfinite

/-- The exact original finite-area geodesic-region statement. -/
theorem originalFiniteAreaGeodesicRegionCore :
    ∀ (Y : Type) (tY : TopologicalSpace Y),
      letI := tY
      ∀ (RY : RiemannSurface Y) (M : HyperbolicSurfaceModel RY)
        (D : OriginalGeodesicBoundaryRegion M),
        D.region = closure
          (fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary) := by
  intro Y tY RY M D
  exact D.eq_closedNielsenCore

end LowDimensionalTopology.Geometry.Surfaces
