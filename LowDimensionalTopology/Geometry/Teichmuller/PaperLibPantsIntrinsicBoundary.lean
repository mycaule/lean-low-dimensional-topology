/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the project-local pants-cover and cuff separation theorems of The
PaperLib contributors, google-deepmind/formal-papers commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsStabilizer
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.PantsCollarShift
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.HyperbolicCover
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedPantsTopology

/-! The actual quotient by the exact pants-tile stabilizer has exactly
three intrinsic boundary circles. These live in the subgroup quotient,
so distinct boundary copies remain distinct even under self-gluing in
the ambient closed surface. This does not assume pants classification.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace TauCeti.UpperHalfPlane.PantsDecomposition

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type} [Fintype ι] [Nonempty ι]
  (P : PantsDecomposition Γ ι)

/-- The actual whole intermediate quotient by the literal pants stabilizer. -/
abbrev PantsOrbitSpace (p : ι) := Quotient (MulAction.orbitRel (P.pantsSubgroup p) ℍ)

/-- The literal quotient projection, retaining the actual native deck action. -/
def pantsOrbitProj (p : ι) : ℍ → P.PantsOrbitSpace p := Quotient.mk _

/-- The projected open kernel of the very same lifted tile region. -/
def pantsOrbitKernel (p : ι) : Set (P.PantsOrbitSpace p) :=
  P.pantsOrbitProj p '' interior (P.pantsCover p)

theorem pantsOrbitProj_smul (p : ι) (γ : P.pantsSubgroup p) (z : ℍ) :
    P.pantsOrbitProj p ((γ.val : PSL(2, ℝ)) • z) = P.pantsOrbitProj p z :=
  Quotient.sound ⟨γ, rfl⟩

theorem continuous_pantsOrbitProj (p : ι) : Continuous (P.pantsOrbitProj p) :=
  continuous_quotient_mk'

theorem isOpenMap_pantsOrbitProj (p : ι) : IsOpenMap (P.pantsOrbitProj p) :=
  MulAction.isOpenQuotientMap_quotientMk.isOpenMap

/-- The inverse image is the entire actual lifted open region. -/
theorem pantsOrbitKernel_preimage (p : ι) :
    P.pantsOrbitProj p ⁻¹' P.pantsOrbitKernel p = interior (P.pantsCover p) := by
  apply subset_antisymm
  · rintro z ⟨w, hw, hwz⟩
    obtain ⟨γ, hγ⟩ := Quotient.eq''.mp hwz
    change (γ.val : PSL(2, ℝ)) • z = w at hγ
    have he := P.smul_pantsCover_of_mem p γ.property
    have hm : (γ.val : PSL(2, ℝ)) • z ∈ interior (P.pantsCover p) := hγ.symm ▸ hw
    have hi : (γ.val : PSL(2, ℝ)) • interior (P.pantsCover p) =
        interior (P.pantsCover p) := by rw [smul_interior_eq, he]
    rw [← hi] at hm
    obtain ⟨v, hv, hvz⟩ := hm
    have hvz' : v = z := (Homeomorph.smul (γ.val : PSL(2, ℝ))).injective hvz
    exact hvz' ▸ hv
  · intro z hz
    exact ⟨z, hz, rfl⟩

theorem isOpen_pantsOrbitKernel (p : ι) : IsOpen (P.pantsOrbitKernel p) :=
  P.isOpenMap_pantsOrbitProj p _ isOpen_interior

/-- The actual closed kernel is the compact octagon's full image. -/
theorem pantsOrbitKernel_closure [DiscreteTopology Γ] (p : ι) :
    closure (P.pantsOrbitKernel p) = P.pantsOrbitProj p '' P.pantsCover p ∧
      P.pantsOrbitProj p '' P.pantsCover p = P.pantsOrbitProj p '' P.pantsOctagon p := by
  have hdom := P.image_pantsCover_eq_image_octagon (P.pantsOrbitProj p) p
    (P.pantsOrbitProj_smul p)
  have hcompact : IsCompact (P.pantsOrbitProj p '' P.pantsCover p) := by
    rw [hdom]
    exact (P.isCompact_pantsOctagon p).image (P.continuous_pantsOrbitProj p)
  refine ⟨?_, hdom⟩
  apply subset_antisymm
  · exact closure_minimal (image_mono interior_subset) hcompact.isClosed
  · rw [← P.closure_interior_pantsCover p]
    exact image_closure_subset_closure_image (P.continuous_pantsOrbitProj p)

theorem isCompact_closure_pantsOrbitKernel [DiscreteTopology Γ] (p : ι) :
    IsCompact (closure (P.pantsOrbitKernel p)) := by
  rw [(P.pantsOrbitKernel_closure p).1, (P.pantsOrbitKernel_closure p).2]
  exact (P.isCompact_pantsOctagon p).image (P.continuous_pantsOrbitProj p)

/-- The frontier here is intrinsic to the subgroup quotient. -/
theorem pantsOrbitKernel_frontier [DiscreteTopology Γ] (p : ι) :
    frontier (P.pantsOrbitKernel p) = P.pantsOrbitProj p '' frontier (P.pantsCover p) := by
  rw [(P.isOpen_pantsOrbitKernel p).frontier_eq, (P.pantsOrbitKernel_closure p).1,
    (P.isClosed_pantsCover p).frontier_eq]
  apply subset_antisymm
  · rintro y ⟨⟨z, hz, rfl⟩, hn⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    exact fun hi => hn ⟨z, hi, rfl⟩
  · rintro _ ⟨z, ⟨hz, hn⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    intro hi
    exact hn ((P.pantsOrbitKernel_preimage p) ▸ hi)

/-- The three literal projected peripheral axes exhaust the entire
intrinsic frontier of the projected kernel. -/
theorem pantsOrbitKernel_frontier_eq_iUnion_axes [DiscreteTopology Γ] (p : ι) :
    frontier (P.pantsOrbitKernel p) =
      ⋃ s : Fin 3, P.pantsOrbitProj p '' range (geodesicLine (P.axis p s)) := by
  rw [P.pantsOrbitKernel_frontier p, P.frontier_pantsCover_eq_iUnion_axes p]
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨γ, s, w, hw, rfl⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion.mpr ⟨s, w, hw, (P.pantsOrbitProj_smul p γ w).symm⟩
  · rintro y hy
    obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.mp hy
    refine ⟨z, mem_iUnion₂.mpr ⟨1, s, ?_⟩, rfl⟩
    simpa only [OneMemClass.coe_one, Subgroup.coe_one, one_smul] using hz

/-- Distinct intrinsic peripheral axes remain disjoint in the exact
subgroup quotient, regardless of their eventual ambient cuff labels. -/
theorem pantsOrbit_peripheral_axes_pairwise_disjoint [DiscreteTopology Γ] (p : ι) :
    Pairwise fun s t : Fin 3 =>
      Disjoint (P.pantsOrbitProj p '' range (geodesicLine (P.axis p s)))
        (P.pantsOrbitProj p '' range (geodesicLine (P.axis p t))) := by
  intro s t hst
  apply disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  obtain ⟨γ, hγ⟩ := Quotient.eq''.mp hwz
  have hmeet : (((1 : P.pantsSubgroup p).val : PSL(2, ℝ)) •
      range (geodesicLine (P.axis p t)) ∩
        (γ.val : PSL(2, ℝ)) • range (geodesicLine (P.axis p s))).Nonempty := by
    refine ⟨w, by simpa only [OneMemClass.coe_one, Subgroup.coe_one, one_smul] using hw, ?_⟩
    exact ⟨z, hz, hγ⟩
  exact hst (P.cuffAxis_inter_iff_pantsSubgroup p |>.mp hmeet).1

end TauCeti.UpperHalfPlane.PantsDecomposition
