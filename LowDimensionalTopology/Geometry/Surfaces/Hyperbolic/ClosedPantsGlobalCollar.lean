/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsBoundaryLabels
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCollars

/-!
# A full actual collar neighborhood of the original cut

The produced collars of all literal completed pieces assemble into one open
collar of their entire disjoint boundary. Its image is saturated for the
actual original gluing projection. Consequently it projects onto an actual
open neighborhood of the whole original geodesic cut, and that neighborhood
together with the original complement is an open cover of the original
surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))
  (seed : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, M.discCover ⁻¹' P.val)
  (W : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, HubbardCutCompletion M P.val (seed P))

/-- The actual full boundary inclusion into all actual completed pieces. -/
def geodesicCompletedBoundaryInclusion :
    C(geodesicCompletedBoundary M L seed, geodesicCompletedCut M L seed) where
  toFun p := ⟨p.1, p.2.val⟩
  continuous_toFun := continuous_sigma fun _P => continuous_sigmaMk.comp continuous_subtype_val

variable (hL : L.Finite) (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val))

include hL hdis hgeo

/-- The actual full boundary inclusion has precisely the original cut as
the inverse image of the original projection. -/
theorem geodesicCompletedBoundaryInclusion_range :
    range (geodesicCompletedBoundaryInclusion M L seed) =
      (geodesicCompletedCutProjection M L seed W) ⁻¹' ⋃₀ L := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact (geodesicCompletedCut_boundary_iff M L seed W hL hdis hgeo ⟨b.1, b.2.val⟩).mp b.2.property
  · intro ha
    exact ⟨⟨a.1, a.2, (geodesicCompletedCut_boundary_iff M L seed W hL hdis hgeo a).mpr ha⟩, rfl⟩

/-- A produced genuine global collar of the entire boundary of one actual
literal completed piece. -/
def geodesicCompletedPieceBoundaryCollar
    (P : {P : Set X // P ∈ geodesicComplementComponents L}) :
    {c : GraphMinor.Surface.bd (HubbardCut M P.val (seed P)) × Ico (0 : ℝ) 1 → HubbardCut M P.val (seed P) //
      TauCeti.IsCollar Subtype.val c} := by
  let := (pantsNielsenExtensionRiemannSurface M P.val (seed P)).t2Space
  let : T2Space (HubbardCut M P.val (seed P)) :=
    (hubbardCutClosedKernelHomeomorph M P.val (seed P)).isEmbedding.t2Space
  let := M.geodesicComplementCut_compactSpace P.val (seed P) L hL hdis hgeo P.property (hcompact P)
  let := M.geodesicComplementCut_chartedSpace L hL hdis hgeo P.val P.property (seed P)
  let h := TauCeti.isCollared_iff.mp (halfSpaceChartedSpace_boundary_isCollared
    (Y := HubbardCut M P.val (seed P)))
  exact ⟨h.choose, h.choose_spec⟩

/-- The actual piece collars assemble on the complete actual boundary
family and retain the actual component in their output. -/
def geodesicCompletedBoundaryCollar
    (p : geodesicCompletedBoundary M L seed × Ico (0 : ℝ) 1) : geodesicCompletedCut M L seed :=
  ⟨p.1.1, (geodesicCompletedPieceBoundaryCollar M L seed hL hdis hgeo hcompact p.1.1).val (p.1.2, p.2)⟩

/-- The assembled actual map is a genuine open collar of the full
unchanged completed-cut boundary inclusion. -/
theorem geodesicCompletedBoundaryCollar_isCollar :
    TauCeti.IsCollar (geodesicCompletedBoundaryInclusion M L seed)
      (geodesicCompletedBoundaryCollar M L seed hL hdis hgeo hcompact) := by
  let C := geodesicCompletedPieceBoundaryCollar M L seed hL hdis hgeo hcompact
  constructor
  · have hs : IsOpenEmbedding (fun p : Σ P : {P : Set X // P ∈ geodesicComplementComponents L},
        GraphMinor.Surface.bd (HubbardCut M P.val (seed P)) × Ico (0 : ℝ) 1 =>
        (⟨p.1, (C p.1).val p.2⟩ : geodesicCompletedCut M L seed)) := by
      exact (Topology.isOpenEmbedding_sigmaMap
        (f₁ := fun P : {P : Set X // P ∈ geodesicComplementComponents L} => P)
        (f₂ := fun P => (C P).val) Function.injective_id).mpr fun P => (C P).property.isOpenEmbedding
    exact hs.comp Homeomorph.sigmaProdDistrib.isOpenEmbedding
  · intro b
    exact congrArg (Sigma.mk b.1) ((C b.1).property.apply_zero b.2)

/-- At an original point away from the cut, equality of actual original
projections identifies the complete actual completed point. -/
theorem geodesicCompletedCutProjection_inj_off_cut
    (a b : geodesicCompletedCut M L seed)
    (hx : geodesicCompletedCutProjection M L seed W a ∉ ⋃₀ L)
    (hab : geodesicCompletedCutProjection M L seed W b = geodesicCompletedCutProjection M L seed W a) : a = b := by
  have hsub := geodesicCompletedCutFiber_subsingleton_off_cut M L seed W hL hdis hgeo
    (geodesicCompletedCutProjection M L seed W a) hx
  have he : (⟨a.1, a.2, rfl⟩ : geodesicCompletedCutFiber M L seed W
      (geodesicCompletedCutProjection M L seed W a)) = ⟨b.1, b.2, hab⟩ :=
    @Subsingleton.elim (geodesicCompletedCutFiber M L seed W
      (geodesicCompletedCutProjection M L seed W a)) hsub _ _
  exact congrArg (fun z : geodesicCompletedCutFiber M L seed W
    (geodesicCompletedCutProjection M L seed W a) => (⟨z.1, z.2.val⟩ : geodesicCompletedCut M L seed)) he

/-- The full collar image is saturated under the actual original gluing:
the only identifications occur on its already entirely included boundary. -/
theorem geodesicCompletedBoundaryCollar_saturated :
    (geodesicCompletedCutProjection M L seed W) ⁻¹'
      ((geodesicCompletedCutProjection M L seed W) ''
        range (geodesicCompletedBoundaryCollar M L seed hL hdis hgeo hcompact)) =
      range (geodesicCompletedBoundaryCollar M L seed hL hdis hgeo hcompact) := by
  apply subset_antisymm
  · rintro a ⟨b, hb, hba⟩
    by_cases hx : geodesicCompletedCutProjection M L seed W a ∈ ⋃₀ L
    · apply (geodesicCompletedBoundaryCollar_isCollar M L seed hL hdis hgeo hcompact).range_subset_range
      rw [geodesicCompletedBoundaryInclusion_range M L seed W hL hdis hgeo]
      exact hx
    · exact (geodesicCompletedCutProjection_inj_off_cut M L seed W hL hdis hgeo a b hx hba) ▸ hb
  · intro a ha
    exact mem_image_of_mem _ ha

/-- An actual open neighborhood of the entire original cut, obtained
from the genuine completed-piece collars. -/
def geodesicCutCollarNeighborhood : Set X :=
  (geodesicCompletedCutProjection M L seed W) ''
    range (geodesicCompletedBoundaryCollar M L seed hL hdis hgeo hcompact)

/-- The original collar neighborhood is open for the unchanged original
surface topology. -/
theorem isOpen_geodesicCutCollarNeighborhood :
    IsOpen (geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact) := by
  apply (geodesicCompletedCutProjection_isQuotientMap M L seed W hL hdis hgeo hcompact).isOpen_preimage.mp
  change IsOpen ((geodesicCompletedCutProjection M L seed W) ⁻¹'
    ((geodesicCompletedCutProjection M L seed W) ''
      range (geodesicCompletedBoundaryCollar M L seed hL hdis hgeo hcompact)))
  rw [geodesicCompletedBoundaryCollar_saturated M L seed W hL hdis hgeo hcompact]
  exact (geodesicCompletedBoundaryCollar_isCollar M L seed hL hdis hgeo hcompact).isOpenEmbedding.isOpen_range

/-- Every point of every original cutting curve lies in the produced
actual original collar neighborhood. -/
theorem geodesicCut_subset_collarNeighborhood :
    ⋃₀ L ⊆ geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact := by
  intro x hx
  obtain ⟨a, rfl⟩ := geodesicCompletedCutProjection_surjective M L seed W hL hdis hgeo x
  refine mem_image_of_mem _ ?_
  apply (geodesicCompletedBoundaryCollar_isCollar M L seed hL hdis hgeo hcompact).range_subset_range
  rw [geodesicCompletedBoundaryInclusion_range M L seed W hL hdis hgeo]
  exact hx

/-- The original complement and the produced collar neighborhood cover
the unchanged entire original surface. -/
theorem geodesicCut_complement_union_collarNeighborhood :
    (⋃₀ L)ᶜ ∪ geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ ⋃₀ L
  · exact Or.inr (geodesicCut_subset_collarNeighborhood M L seed W hL hdis hgeo hcompact hx)
  · exact Or.inl hx

end LowDimensionalTopology.Geometry.Surfaces
