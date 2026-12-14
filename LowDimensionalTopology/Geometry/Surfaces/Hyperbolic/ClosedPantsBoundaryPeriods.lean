/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsBoundaryGeodesics
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutGeodesicFrontier
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryLinePeriod
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryStabilizers
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryStabilizers

/-!
# Full ambient cuff periods preserve the actual adjacent finite-cut pieces

The collar theorem isolates a prescribed cut cuff from the other finite cut
curves. Its actual full-period transformation preserves each adjacent chosen
lift component by the existing path in the canonical strip. These conclusions
use the finite original geodesic cut, without a pants-type premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (P : Set X) (hP : P ∈ geodesicComplementComponents L)

include hL hdis hgeo hP

/-- The canonical tube of an actual frontier cuff meets the whole finite-cut
frontier precisely in that cuff's whole original trace. -/
theorem HyperbolicSurfaceModel.geodesicComplement_frontier_inter_cuff_tube
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hqL : range q.curve ∈ L) (hqF : range q.curve ⊆ frontier P) :
    frontier P ∩ q.tubularNeighborhood (collarHalfWidth q.length.toReal) = range q.curve := by
  have hgeo' : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M, range r.curve = C := by
    intro C hC
    obtain ⟨r, _hr, htrace⟩ := hgeo C hC
    exact ⟨r, htrace⟩
  apply subset_antisymm
  · rintro y ⟨hy, hytube⟩
    obtain ⟨T, hTL, hyT⟩ := mem_sUnion.mp
      (M.geodesicComplement_frontier_subset_cut L hL hgeo' P hP hy)
    by_cases hTq : T = range q.curve
    · exact hTq ▸ hyT
    obtain ⟨r, hr, htrace⟩ := hgeo T hTL
    have hqr : Disjoint (range q.curve) (range r.curve) := by
      rw [htrace]
      exact hdis hqL hTL (Ne.symm hTq)
    have hyR : y ∈ r.tubularNeighborhood (collarHalfWidth r.length.toReal) :=
      r.trace_subset_tubularNeighborhood _ (collarHalfWidth_pos r.length_toReal_pos)
        (htrace.symm ▸ hyT)
    exact False.elim (disjoint_left.mp
      (q.disjoint_tubularNeighborhood_collarHalfWidth r hq hr hqr) hytube hyR)
  · intro y hy
    exact ⟨hqF hy, q.trace_subset_tubularNeighborhood _
      (collarHalfWidth_pos q.length_toReal_pos) hy⟩

/-- A prescribed actual frontier cuff has an isolated canonical strip on
its full original period axis, without a pants classification. -/
theorem HyperbolicSurfaceModel.geodesicComplement_boundary_canonical_strip
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hqL : range q.curve ∈ L) (hqF : range q.curve ⊆ frontier P) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2),
      (∀ u : ℍ, M.halfPlaneCover (A • u) = M.halfPlaneCover u) ∧
      LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      range q.curve = M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier ∧
      IsOpen (hCanonicalRegion A) ∧
      (hHyperbolicAxis A hA ht).carrier ⊆ hCanonicalRegion A ∧
      hCanonicalRegion A ∩ M.halfPlaneCover ⁻¹' frontier P = (hHyperbolicAxis A hA ht).carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, ht, hAΓ, hcov, haxis, hO, hLO, htraceO⟩ := q.exists_canonical_trace_strip hp hq
  refine ⟨A, hA, ht, (hΓ A).mp hAΓ, hcov, haxis, hO, hLO, ?_⟩
  apply subset_antisymm
  · rintro u ⟨hu, huf⟩
    have hqtube : M.halfPlaneCover u ∈ q.tubularNeighborhood (collarHalfWidth q.length.toReal) := by
      rw [q.tubularNeighborhood_collarHalfWidth_eq_canonical_image hp A hAΓ ht hcov]
      exact ⟨u, hu, rfl⟩
    have hqu : M.halfPlaneCover u ∈ range q.curve := by
      rw [← M.geodesicComplement_frontier_inter_cuff_tube L hL hdis hgeo P hP q hq hqL hqF]
      exact ⟨huf, hqtube⟩
    exact htraceO ▸ (show u ∈ hCanonicalRegion A ∩ M.halfPlaneCover ⁻¹' range q.curve from ⟨hu, hqu⟩)
  · intro u hu
    exact ⟨hLO hu, hqF (haxis.symm ▸ ⟨u, hu, rfl⟩)⟩

/-- The actual full period of a finite-cut frontier cuff preserves every
adjacent chosen lift component. Two sides may be in the same original piece. -/
theorem HyperbolicSurfaceModel.geodesicComplement_boundary_period_preserves_components
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hqL : range q.curve ∈ L) (hqF : range q.curve ⊆ frontier P) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2),
      (∀ u : ℍ, M.halfPlaneCover (A • u) = M.halfPlaneCover u) ∧
      LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      range q.curve = M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier ∧
      ∀ z : M.halfPlaneCover ⁻¹' P,
        (closure (connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val) ∩
          (hHyperbolicAxis A hA ht).carrier).Nonempty →
        (A • · : ℍ → ℍ) '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val =
          connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val := by
  obtain ⟨A, hA, ht, hdeck, hcov, haxis, hopen, hsub, hstrip⟩ :=
    M.geodesicComplement_boundary_canonical_strip L hL hdis hgeo P hP q hq hqL hqF
  have hgeo' : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M, range r.curve = C := by
    intro C hC
    obtain ⟨r, _hr, htrace⟩ := hgeo C hC
    exact ⟨r, htrace⟩
  have hPo := (M.geodesicComplement_open_pathConnected L hL hgeo' P hP).1
  refine ⟨A, hA, ht, hdeck, hcov, haxis, ?_⟩
  intro z hmeet
  obtain ⟨u, huC, huL⟩ := hmeet
  exact isolated_boundary_period_component hPo A hA ht hdeck hstrip z
    (mem_closure_iff.mp huC (hCanonicalRegion A) hopen (hsub huL))

/-- Every actual complete frontier line of the finite original cut has
the full simple ambient cuff period preserving its prescribed adjacent lift.
The produced geodesic belongs to the given original cut family. -/
theorem HyperbolicSurfaceModel.geodesicComplement_boundary_line_simple_period
    (z : M.halfPlaneCover ⁻¹' P) (l : HalfPlaneLine)
    (hl : M.halfPlaneCover '' l.carrier ⊆ frontier P)
    (hmeet : (closure (connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val) ∩ l.carrier).Nonempty) :
    ∃ (q : OriginalClosedGeodesic M)
      (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2),
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      (∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w) ∧
      LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      hHyperbolicAxis A hA ht = l ∧ range q.curve = M.halfPlaneCover '' l.carrier ∧
      (A • · : ℍ → ℍ) '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val =
        connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val ∧ range q.curve ∈ L := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let V := M.halfPlaneCover ⁻¹' P
  let C := connectedComponentIn V z.val
  have hgeo' : ∀ T ∈ L, ∃ r : OriginalClosedGeodesic M, range r.curve = T := by
    intro T hT
    obtain ⟨r, _hr, htrace⟩ := hgeo T hT
    exact ⟨r, htrace⟩
  have hfrontCut := M.geodesicComplement_frontier_subset_cut L hL hgeo' P hP
  obtain ⟨u, huC, hul⟩ := hmeet
  have huF : M.halfPlaneCover u ∈ frontier P := hl ⟨u, hul, rfl⟩
  obtain ⟨T, hTL, huT⟩ := mem_sUnion.mp (hfrontCut huF)
  obtain ⟨q, hq, hqT⟩ := hgeo T hTL
  have hqL : range q.curve ∈ L := hqT.symm ▸ hTL
  have hqF : range q.curve ⊆ frontier P := hqT.symm ▸
    M.geodesicComplement_frontier_contains_trace L hL hdis hgeo P hP T hTL
      ⟨M.halfPlaneCover u, huT, huF⟩
  obtain ⟨A, hA, ht, hdeckA, hcovA, haxisA, hperiod⟩ :=
    M.geodesicComplement_boundary_period_preserves_components L hL hdis hgeo P hP q hq hqL hqF
  have huq : M.halfPlaneCover u ∈ range q.curve := hqT.symm ▸ huT
  obtain ⟨v, hv, hpvu⟩ := haxisA ▸ huq
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v u).mp hpvu
  have hdeckg := (hΓ g).mp hg
  let B := g * A * g⁻¹
  have hB : realSLMobius B ≠ 1 := hSL_nontrivial_conjugation A g hA
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by dsimp only [B]; rwa [hSL_trace_conjugation]
  have hdeckB (w : ℍ) : M.halfPlaneCover (B • w) = M.halfPlaneCover w := by
    dsimp only [B]
    simp only [mul_smul]
    rw [hdeckg, hdeckA, ← hdeckg (g⁻¹ • w), smul_inv_smul]
  have hcovB : LiZhongQC.Covers M.halfPlaneCover B q.toLoop := by
    obtain ⟨γ, hγ, hproj, hend⟩ := hcovA
    refine ⟨fun t => g • γ t, (continuous_const_smul g).comp_continuousOn hγ, ?_, ?_⟩
    · intro t htI
      rw [hdeckg, hproj t htI]
    · change g • γ 1 = B • (g • γ 0)
      rw [hend]
      simp only [B, mul_smul, inv_smul_smul]
  have hBaxis : range q.curve = M.halfPlaneCover '' (hHyperbolicAxis B hB htB).carrier :=
    q.trace_eq_axis_image_of_covers hp B ((hΓ B).mpr hdeckB) hB htB hcovB
  have huB : u ∈ (hHyperbolicAxis B hB htB).carrier := by
    rw [hHyperbolicAxis_conjugation A g hA ht, HalfPlaneLine.realGLMap_carrier]
    exact ⟨v, hv, hgv⟩
  have hBF : M.halfPlaneCover '' (hHyperbolicAxis B hB htB).carrier ⊆ frontier P :=
    hBaxis ▸ hqF
  obtain ⟨k, O, hO, huO, _hkO, hOK⟩ :=
    M.halfPlane_geodesicCut_isolated_line L hL hdis hgeo u (hfrontCut huF)
  have hlk : l = k := halfPlaneLine_eq_of_open_segment k l O hO ⟨u, hul, huO⟩ (by
    intro w hw
    exact hOK ▸ (show w ∈ O ∩ M.halfPlaneCover ⁻¹' ⋃₀ L from
      ⟨hw.2, hfrontCut (hl ⟨w, hw.1, rfl⟩)⟩))
  have hBk : hHyperbolicAxis B hB htB = k :=
    halfPlaneLine_eq_of_open_segment k _ O hO ⟨u, huB, huO⟩ (by
      intro w hw
      exact hOK ▸ (show w ∈ O ∩ M.halfPlaneCover ⁻¹' ⋃₀ L from
        ⟨hw.2, hfrontCut (hBF ⟨w, hw.1, rfl⟩)⟩))
  have hBl : hHyperbolicAxis B hB htB = l := hBk.trans hlk.symm
  let G := (hSLIsometry g).toHomeomorph
  have hGV : G '' V = V := by
    apply subset_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      change M.halfPlaneCover (g • w) ∈ P
      rwa [hdeckg]
    · intro w hw
      refine ⟨g⁻¹ • w, ?_, smul_inv_smul g w⟩
      change M.halfPlaneCover (g⁻¹ • w) ∈ P
      rw [← hdeckg (g⁻¹ • w), smul_inv_smul]
      exact hw
  let z' : V := ⟨g⁻¹ • z.val, by
    change M.halfPlaneCover (g⁻¹ • z.val) ∈ P
    rw [← hdeckg (g⁻¹ • z.val), smul_inv_smul]
    exact z.property⟩
  let C' := connectedComponentIn V z'.val
  have hGC : G '' C' = C := by
    rw [G.image_connectedComponentIn z'.property, hGV]
    change connectedComponentIn V (g • (g⁻¹ • z.val)) = C
    rw [smul_inv_smul]
  have hvC' : v ∈ closure C' := by
    apply G.injective.mem_set_image.mp
    rw [G.image_closure, hGC]
    change g • v ∈ closure C
    rw [hgv]
    exact huC
  have hAC' : (A • · : ℍ → ℍ) '' C' = C' := hperiod z' ⟨v, hvC', hv⟩
  have hBC : (B • · : ℍ → ℍ) '' C = C := by
    have hfun : (fun w : ℍ => B • G w) = (fun w : ℍ => G (A • w)) := by
      funext w
      change (g * A * g⁻¹) • (g • w) = g • (A • w)
      simp only [mul_smul, inv_smul_smul]
    rw [← hGC, image_image, hfun, ← image_image, hAC']
  refine ⟨q, B, hB, htB, hq, hdeckB, hcovB, hBl, ?_, hBC, hqL⟩
  rwa [hBl] at hBaxis

end LowDimensionalTopology.Geometry.Surfaces
