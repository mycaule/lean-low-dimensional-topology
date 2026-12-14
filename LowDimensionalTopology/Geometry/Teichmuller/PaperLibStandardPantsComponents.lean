/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the project-local standard pants tile and cuff geometry of The PaperLib
contributors, google-deepmind/formal-papers commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsCurves
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicPantsDecomposition
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.PantsCoverRegion
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.BaerIsotopy
import all LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.BaerIsotopy
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.HyperbolicPants
import all LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.HyperbolicPants

/-! The actual standard cuff complement has exactly the specified
`2g - 2` pants-tile components. This identifies all connected components of
the literal cuff complement, without assuming a reference FN realization
or any pants-type classification of arbitrary maximal systems.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A disjoint open connected cover gives the actual connected component
through every point of any member. -/
theorem connectedComponentIn_eq_of_disjoint_open_cover
    {Y ι : Type} [TopologicalSpace Y] (U : ι → Set Y)
    (hopen : ∀ i, IsOpen (U i)) (hconn : ∀ i, IsPreconnected (U i))
    (hdis : Pairwise fun i j => Disjoint (U i) (U j))
    (i : ι) {x : Y} (hx : x ∈ U i) :
    connectedComponentIn (⋃ j, U j) x = U i := by
  have hsub : U i ⊆ ⋃ j, U j := subset_iUnion U i
  have hxC := mem_connectedComponentIn (hsub hx)
  apply subset_antisymm
  · let V := ⋃ j : {j : ι // j ≠ i}, U j.val
    have hV : IsOpen V := isOpen_iUnion fun j => hopen j.val
    have hUV : Disjoint (U i) V := by
      apply disjoint_left.mpr
      intro y hy hyV
      obtain ⟨j, hyj⟩ := mem_iUnion.mp hyV
      exact disjoint_left.mp (hdis j.property.symm) hy hyj
    have hcover : connectedComponentIn (⋃ j, U j) x ⊆ U i ∪ V := by
      intro y hy
      obtain ⟨j, hyj⟩ := mem_iUnion.mp (connectedComponentIn_subset (⋃ j, U j) x hy)
      by_cases he : j = i
      · exact Or.inl (he ▸ hyj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hyj⟩)
    rcases isPreconnected_connectedComponentIn.subset_or_subset (hopen i) hV hUV hcover with h | h
    · exact h
    · exact False.elim (disjoint_left.mp hUV hx (h hxC))
  · exact (hconn i).subset_connectedComponentIn hx hsub

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces TauCeti.UpperHalfPlane
open TauCeti.UpperHalfPlane.PantsDecomposition
open Matrix.ProjectiveSpecialLinearGroup

variable {g : ℕ} (hg : 2 ≤ g)
local notation "P" => standardPantsDecomposition hg
local notation "Γ" => hyperbolicSurfaceGroup hg
local notation "π" => hyperbolicSurfaceProj hg

/-- The literal union of the actual standard cuff circle traces. -/
def paperLibStandardPantsCut : Set (HyperbolicSurface hg) :=
  ⋃ j : Fin (3 * g - 3), range (paperLibStandardPantsCircle hg j).val

/-- The literal projected open region of the specified standard pants tiles. -/
def paperLibStandardPantsComponent (p : Fin (2 * g - 3 + 1)) : Set (HyperbolicSurface hg) :=
  π '' interior ((P).pantsCover p)

private theorem standard_proj_smul (γ : Γ) (z : ℍ) : π ((γ : PSL(2, ℝ)) • z) = π z :=
  Quotient.sound ⟨γ, rfl⟩

private theorem allCuffAxes_smul_mem (γ : Γ) {z : ℍ} (hz : z ∈ (P).allCuffAxes) :
    (γ : PSL(2, ℝ)) • z ∈ (P).allCuffAxes := by
  rw [(P).allCuffAxes_def] at hz ⊢
  obtain ⟨δ, hδ⟩ := mem_iUnion.mp hz
  obtain ⟨p, s, hps⟩ := mem_iUnion₂.mp hδ
  obtain ⟨w, hw, hwz⟩ := hps
  exact mem_iUnion.mpr ⟨γ * δ, mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨s,
    w, hw, by simpa only [Subgroup.coe_mul, mul_smul] using congrArg (fun y => (γ : PSL(2, ℝ)) • y) hwz⟩⟩⟩

/-- The actual standard cuff traces are exactly the projection of all
actual boundary axes of the standard pants tiling. -/
theorem paperLibStandardPantsCut_eq_projected_allCuffAxes :
    paperLibStandardPantsCut hg = π '' (P).allCuffAxes := by
  apply subset_antisymm
  · intro y hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    rw [paperLibStandardPantsCircle_range] at hk
    obtain ⟨z, hz, rfl⟩ := hk
    let p := ofRawIdx hg (standardCuffRawSlot hg k).1
    let s := orientSlot hg (standardCuffRawSlot hg k).2
    have hax : range (geodesicLine (hyperbolicAxis (standardCuff_isHyperbolic hg k))) =
        range (geodesicLine ((P).axis p s)) := by
      rw [(P).axis_def]
      exact axis_range_eq_of_eq_or_inv hg (standardCuff_ne_one hg k)
        (pantsGen_ne_one hg (toRawIdx hg p) s) (standardCuff_eq_pantsGen_or_inv hg k)
    refine ⟨z, ?_, rfl⟩
    rw [(P).allCuffAxes_def]
    refine mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨s, ?_⟩⟩⟩
    simpa only [Subgroup.coe_one, one_smul] using hax ▸ hz
  · rintro _ ⟨z, hz, rfl⟩
    rw [(P).allCuffAxes_def] at hz
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hz
    obtain ⟨p, s, hps⟩ := mem_iUnion₂.mp hγ
    obtain ⟨k, δ, hax⟩ := exists_standardCuff_axis_eq_pantsAxis hg γ p s
    rw [hax, ← smul_range_geodesicLine] at hps
    obtain ⟨w, hw, hwz⟩ := hps
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [paperLibStandardPantsCircle_range]
    refine ⟨w, hw, ?_⟩
    have hh := congrArg π hwz
    change π ((δ : PSL(2, ℝ)) • w) = π z at hh
    rw [standard_proj_smul] at hh
    exact hh

/-- The full inverse image of the literal standard cuff cut is exactly
the union of all actual cuff axes of the standard tiling. -/
theorem paperLibStandardPantsCut_preimage :
    π ⁻¹' paperLibStandardPantsCut hg = (P).allCuffAxes := by
  rw [paperLibStandardPantsCut_eq_projected_allCuffAxes]
  apply subset_antisymm
  · rintro z ⟨w, hw, hwz⟩
    obtain ⟨δ, hδ⟩ := Quotient.eq''.mp hwz
    have hδ' : (δ : PSL(2, ℝ)) • z = w := hδ
    have hh := allCuffAxes_smul_mem hg δ⁻¹ hw
    simpa only [← hδ', Subgroup.coe_inv, inv_smul_smul] using hh
  · intro z hz
    exact ⟨z, hz, rfl⟩

/-- Every specified projected pants-tile region is open in the actual
standard quotient surface. -/
theorem paperLibStandardPantsComponent_isOpen (p : Fin (2 * g - 3 + 1)) :
    IsOpen (paperLibStandardPantsComponent hg p) :=
  (hyperbolicSurfaceProj_isQuotientCoveringMap hg).isCoveringMap.isOpenMap _ isOpen_interior

/-- Every specified projected pants-tile region is nonempty and connected. -/
theorem paperLibStandardPantsComponent_isConnected (p : Fin (2 * g - 3 + 1)) :
    IsConnected (paperLibStandardPantsComponent hg p) := by
  have hconn : IsPreconnected (interior ((P).pantsCover p)) := by
    rw [show interior ((P).pantsCover p) = ⋂ idx : (P).pantsSubgroup p × Fin 3,
        leftHalfPlane ((idx.1.1 : PSL(2, ℝ)) * (P).axis p idx.2) by
      ext z
      simp [(P).interior_pantsCover_eq_iInter_leftHalfPlane p, smul_leftHalfPlane]]
    exact isPreconnected_iInter_leftHalfPlane _
  exact ⟨((P).nonempty_interior_pantsCover p).image π,
    hconn.image π (hyperbolicSurfaceProj_isQuotientCoveringMap hg).continuous.continuousOn⟩

/-- Different specified projected pants regions are genuinely disjoint. -/
theorem paperLibStandardPantsComponent_pairwise_disjoint :
    Pairwise fun p q => Disjoint (paperLibStandardPantsComponent hg p)
      (paperLibStandardPantsComponent hg q) := by
  intro p q hpq
  apply disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  obtain ⟨δ, hδ⟩ := Quotient.eq''.mp hwz.symm
  apply hpq
  apply ((P).eq_of_inter_interior_smul_pantsCover (γ₁ := 1) (γ₂ := δ) ?_).1
  refine ⟨z, by simpa only [Subgroup.coe_one, one_smul] using hz, ?_⟩
  rw [← smul_interior_eq]
  exact ⟨w, hw, hδ⟩

/-- The specified projected pants regions cover exactly the literal
complement of all actual standard cuff circle traces. -/
theorem iUnion_paperLibStandardPantsComponent :
    (⋃ p, paperLibStandardPantsComponent hg p) = (paperLibStandardPantsCut hg)ᶜ := by
  apply subset_antisymm
  · intro y hy
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.mp hy
    intro hcut
    have hall : z ∈ (P).allCuffAxes := paperLibStandardPantsCut_preimage hg ▸ hcut
    exact disjoint_left.mp ((P).disjoint_interior_pantsCover_allCuffAxes p) hz hall
  · intro y hy
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective y
    have hzn : z ∉ (P).allCuffAxes := by
      intro hz
      have hzcut : z ∈ π ⁻¹' paperLibStandardPantsCut hg :=
        (paperLibStandardPantsCut_preimage hg).symm ▸ hz
      exact hy hzcut
    have hzcover : z ∈ ⋃ (γ : Γ) (p : Fin (2 * g - 3 + 1)),
        (γ : PSL(2, ℝ)) • (P).pantsCover p := by rw [(P).iUnion_smul_pantsCover]; trivial
    obtain ⟨γ, p, hz⟩ := mem_iUnion₂.mp hzcover
    have hzint : z ∈ interior ((γ : PSL(2, ℝ)) • (P).pantsCover p) := by
      by_contra hn
      have hfr : z ∈ frontier ((γ : PSL(2, ℝ)) • (P).pantsCover p) := ⟨subset_closure hz, hn⟩
      rw [← smul_frontier_eq] at hfr
      obtain ⟨w, hw, hwz⟩ := hfr
      exact hzn (hwz ▸ allCuffAxes_smul_mem hg γ ((P).frontier_pantsCover_subset_allCuffAxes p hw))
    rw [← smul_interior_eq] at hzint
    obtain ⟨w, hw, hwz⟩ := hzint
    refine mem_iUnion.mpr ⟨p, w, hw, ?_⟩
    exact (standard_proj_smul hg γ w).symm.trans (congrArg π hwz)

/-- Every specified standard pants-tile region is exactly the actual
connected component of the literal standard cuff complement through each
of its points. -/
theorem paperLibStandardPantsComponent_connectedComponentIn
    (p : Fin (2 * g - 3 + 1)) {x : HyperbolicSurface hg}
    (hx : x ∈ paperLibStandardPantsComponent hg p) :
    connectedComponentIn (paperLibStandardPantsCut hg)ᶜ x = paperLibStandardPantsComponent hg p := by
  rw [← iUnion_paperLibStandardPantsComponent hg]
  exact connectedComponentIn_eq_of_disjoint_open_cover (paperLibStandardPantsComponent hg)
    (paperLibStandardPantsComponent_isOpen hg)
    (fun p => (paperLibStandardPantsComponent_isConnected hg p).isPreconnected)
    (paperLibStandardPantsComponent_pairwise_disjoint hg) p hx

/-- Each specified open pants-tile region belongs to the literal full
complement-component family of the actual standard cuffs. -/
theorem paperLibStandardPantsComponent_mem (p : Fin (2 * g - 3 + 1)) :
    paperLibStandardPantsComponent hg p ∈
      geodesicComplementComponents (range (fun j => range (paperLibStandardPantsCircle hg j).val)) := by
  obtain ⟨x, hx⟩ := (paperLibStandardPantsComponent_isConnected hg p).nonempty
  have hxV : x ∈ (paperLibStandardPantsCut hg)ᶜ :=
    iUnion_paperLibStandardPantsComponent hg ▸ mem_iUnion.mpr ⟨p, hx⟩
  refine ⟨x, ?_, ?_⟩
  · simpa only [sUnion_range, paperLibStandardPantsCut] using hxV
  · simpa only [sUnion_range, paperLibStandardPantsCut] using
      paperLibStandardPantsComponent_connectedComponentIn hg p hx

/-- The exact `2g - 2` standard pants-tile labels enumerate ALL actual
connected components of the literal actual standard cuff complement.
No component is selected or omitted by a separate classification premise. -/
def paperLibStandardPantsComponentEquiv :
    Fin (2 * g - 2) ≃
      {C : Set (HyperbolicSurface hg) //
        C ∈ geodesicComplementComponents
          (range (fun j => range (paperLibStandardPantsCircle hg j).val))} := by
  classical
  let f (p : Fin (2 * g - 3 + 1)) :
      {C : Set (HyperbolicSurface hg) //
        C ∈ geodesicComplementComponents
          (range (fun j => range (paperLibStandardPantsCircle hg j).val))} :=
    ⟨paperLibStandardPantsComponent hg p, paperLibStandardPantsComponent_mem hg p⟩
  have hinj : Function.Injective f := by
    intro p q he
    by_contra hpq
    have heSet : paperLibStandardPantsComponent hg p = paperLibStandardPantsComponent hg q :=
      congrArg Subtype.val he
    obtain ⟨x, hx⟩ := (paperLibStandardPantsComponent_isConnected hg p).nonempty
    exact disjoint_left.mp (paperLibStandardPantsComponent_pairwise_disjoint hg hpq) hx (heSet ▸ hx)
  have hsurj : Function.Surjective f := by
    intro C
    obtain ⟨x, hx, hCx⟩ := C.property
    have hxV : x ∈ (paperLibStandardPantsCut hg)ᶜ := by
      simpa only [sUnion_range, paperLibStandardPantsCut] using hx
    rw [← iUnion_paperLibStandardPantsComponent hg] at hxV
    obtain ⟨p, hp⟩ := mem_iUnion.mp hxV
    refine ⟨p, Subtype.ext ?_⟩
    change paperLibStandardPantsComponent hg p = C.val
    exact (paperLibStandardPantsComponent_connectedComponentIn hg p hp).symm.trans
      (by simpa only [sUnion_range, paperLibStandardPantsCut] using hCx)
  exact (finCongr (by omega : 2 * g - 2 = 2 * g - 3 + 1)).trans
    (Equiv.ofBijective f ⟨hinj, hsurj⟩)

/-- The literal actual standard cuff complement has exactly `2g - 2`
connected components. -/
theorem paperLibStandardPantsComponents_ncard :
    (geodesicComplementComponents
      (range (fun j => range (paperLibStandardPantsCircle hg j).val))).ncard = 2 * g - 2 := by
  rw [← Nat.card_coe_set_eq]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Nat.card_congr (paperLibStandardPantsComponentEquiv hg).symm

end LowDimensionalTopology.Geometry.Teichmuller
