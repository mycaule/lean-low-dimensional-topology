/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteCutCoreArea
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffTraceIsometricImage
public import LowDimensionalTopology.Geometry.Fuchsian.NielsenNoInteriorGeodesicClassification
public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreBoundaryComponents
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsIndexedCuffs

/-! Recognition of a maximal finite-area cut piece with arbitrary cusp count. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups

/-- The number of actual projected boundary circles is the cuff count in the
signature, independently of how many cusps occur. -/
theorem frontierComponents_ncard_of_nielsen_signature
    {H : Subgroup Mobius.complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
    {hNE : DiscreteGroups.IsNonElementary H} {hFG : H.FG}
    {u v : ℕ} (h : HasNielsenFuchsianSignature P hNE hFG 0 [] u v) :
    {S : Set (Surfaces.MobiusDomainQuotient P.domain) |
      ∃ x ∈ frontier (threeBoundaryOpenCore P hNE),
        connectedComponentIn (frontier (threeBoundaryOpenCore P hNE)) x = S}.ncard = v := by
  obtain ⟨w, hw, hwN, J, hc, hv, n, S, hr, hg, ho, hp, hb⟩ := h
  calc
    _ = Nat.card (FuchsianBoundaryHyperbolicCyclicConjugacyClasses P.asFuchsianDisc) :=
      threeBoundaryOpenCore_frontierComponents_ncard_eq_classes
        (dirichletDomain_isConvexFuchsianPolygon P w hw) hNE hFG
        (finitelyGenerated_dirichlet_sides_finite P hNE hFG w hw) w
        (dirichletDomain_center_mem P w hw) hwN J hc hv
    _ = v := hb.symm

open LowDimensionalTopology.Geometry.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)

include hL hgeo hP

/-- An embedded geodesic in the open kernel projects with its original period. -/
theorem HyperbolicSurfaceModel.finiteCut_no_simple_in_kernel
    (hmax : ∀ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) → ¬ range r.curve ⊆ P)
    (q : OriginalClosedGeodesic (threeBoundaryQuotientModel
      (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s))
      (pantsNielsenExtensionModel M P s).no_elliptic))
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → _)) :
    ¬ range q.curve ⊆ pantsNielsenKernel M P s := by
  intro ht
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  let W := M.geodesicComplementCutCompletion L hL hgeo' P hP s
  let N₀ := pantsNielsenExtensionModel M P s
  let D := originalHyperbolicDiscGroup N₀
  let N := threeBoundaryQuotientModel D N₀.no_elliptic
  let π := pantsNielsenExtensionProjection M P s
  let F : C(range q.curve, X) := ⟨fun y => π y.val, π.continuous.comp continuous_subtype_val⟩
  have hi : Function.Injective F := by
    intro x y h
    exact Subtype.ext (HubbardCutCompletion.projection_kernel_injOn M P s W
      (ht x.property) (ht y.property) h)
  let := (threeBoundaryQuotientRiemannSurface D).toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _, hp⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨T, hTΓ, hcov, hT, htr⟩ := q.exists_actual_hyperbolic_cover hp
  have haxis := q.trace_eq_axis_image_of_covers hp T hTΓ hT htr hcov
  obtain ⟨r, _, hr, he, _⟩ := q.exists_simple_image_of_trace_covering_realSL (N := M)
    hq (hHyperbolicAxis T hT htr) haxis 1 F hi (fun z _ => by rw [one_smul]; rfl)
  apply hmax r hr
  rw [he]
  apply Subset.trans _ (HubbardCutCompletion.projection_kernel_image M P s W).subset
  rintro _ ⟨x, rfl⟩
  exact ⟨x.val, ht x.property, rfl⟩

/-- The signature records precisely the intrinsic cuff count of this literal completion. -/
theorem HyperbolicSurfaceModel.finiteCut_cuff_count
    (W : HubbardCutCompletion M P s) (hNE : IsNonElementary (pantsNielsenStabilizer M P s))
    {hFG : (pantsNielsenStabilizer M P s).FG} {u v : ℕ}
    (hSig : HasNielsenFuchsianSignature (originalHyperbolicDiscGroup
      (pantsNielsenExtensionModel M P s)) hNE hFG 0 [] u v)
    (he : pantsNielsenKernel M P s = threeBoundaryOpenCore
      (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)) hNE) :
    (GraphMinor.Surface.cuffs (HubbardCut M P s)).ncard = v := by
  have h := Nat.card_congr (M.geodesicComplementCutCuffKernelEquiv L hL hgeo P hP s W)
  rw [Nat.card_coe_set_eq] at h
  refine h.trans ?_
  rw [he]
  exact (Nat.card_coe_set_eq _).trans (frontierComponents_ncard_of_nielsen_signature hSig)

include hdis in
/-- Maximality removes all interior simple geodesics. The finite-area cut therefore
has genus zero and three ends in total. -/
theorem HyperbolicSurfaceModel.finiteCut_pants_signature
    [MeasurableSpace X] [BorelSpace X] (ha : M.areaMeasure P < ⊤)
    (hNE : IsNonElementary (pantsNielsenStabilizer M P s))
    (hmax : ∀ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) → ¬ range r.curve ⊆ P) :
    ∃ (hFG : (pantsNielsenStabilizer M P s).FG) (u v : ℕ),
      HasNielsenFuchsianSignature (originalHyperbolicDiscGroup
        (pantsNielsenExtensionModel M P s)) hNE hFG 0 [] u v ∧ u + v = 3 ∧
      pantsNielsenKernel M P s = threeBoundaryOpenCore
        (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)) hNE := by
  obtain ⟨hFG, _, he⟩ := M.finiteCut_fg_and_core_of_finite_area L hL hdis hgeo P hP s ha hNE
  let N := pantsNielsenExtensionModel M P s
  let D := originalHyperbolicDiscGroup N
  have hmax' (q : OriginalClosedGeodesic (threeBoundaryQuotientModel D N.no_elliptic))
      (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → _)) :
      ¬ range q.curve ⊆ threeBoundaryOpenCore D hNE := by
    intro h
    exact M.finiteCut_no_simple_in_kernel L hL hgeo P hP s hmax q hq (h.trans he.symm.subset)
  obtain ⟨u, v, hSig, huv⟩ :=
    exists_generalizedPantsSignature_of_no_interior_simple_geodesic D hNE hFG N.no_elliptic hmax'
  exact ⟨hFG, u, v, hSig, huv, he⟩

end LowDimensionalTopology.Geometry.Surfaces
