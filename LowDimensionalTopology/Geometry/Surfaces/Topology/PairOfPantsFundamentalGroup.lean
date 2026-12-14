module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOpenCover
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsConnectivity
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import LowDimensionalTopology.External.TauCeti.Topology.Homotopy.HomotopyEquiv
public import LowDimensionalTopology.External.TauCeti.GroupTheory.CoprodI

/-! The fundamental group of the actual planar pants is free on two generators.
This consumes TauCeti's full based van Kampen theorem, its circle computation,
and its homotopy invariance, together with the genuine two annular patches.
Peripheral loop identifications remain separate from this abstract computation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces

def pantsPlanarBasepoint : pantsPlanarRegion := ⟨0, by norm_num [pantsPlanarRegion]⟩

def pantsAnnularPatch (i : Fin 2) : Set pantsPlanarRegion :=
  if i = 0 then pantsLeftPatch else pantsRightPatch

def pantsAnnularPatchCircleHomotopyEquiv (i : Fin 2) : pantsAnnularPatch i ≃ₕ Circle := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact pantsLeftPatchCircleHomotopyEquiv
  · have hj : j = 0 := Fin.eq_zero j
    subst j
    exact pantsRightPatchCircleHomotopyEquiv

theorem pantsAnnularPatch_isPathConnected (i : Fin 2) : IsPathConnected (pantsAnnularPatch i) := by
  let : PathConnectedSpace (pantsAnnularPatch i) :=
    (pantsAnnularPatchCircleHomotopyEquiv i).symm.pathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem pantsAnnularPatch_nhds_cover (z : pantsPlanarRegion) : ∃ i, pantsAnnularPatch i ∈ 𝓝 z := by
  have hz : z ∈ pantsLeftPatch ∪ pantsRightPatch := pantsPatches_cover.symm ▸ mem_univ z
  rcases hz with hl | hr
  · exact ⟨0, pantsLeftPatch_isOpen.mem_nhds hl⟩
  · exact ⟨1, pantsRightPatch_isOpen.mem_nhds hr⟩

theorem pantsAnnularPatch_contains_overlap (i : Fin 2) :
    pantsLeftPatch ∩ pantsRightPatch ⊆ pantsAnnularPatch i := by
  fin_cases i
  · exact inter_subset_left
  · exact inter_subset_right

theorem pantsAnnularPatch_pairwise_overlap :
    Pairwise fun i j : Fin 2 => pantsAnnularPatch i ∩ pantsAnnularPatch j ⊆
      pantsLeftPatch ∩ pantsRightPatch := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact subset_rfl
  · exact fun z hz => ⟨hz.2, hz.1⟩
  · exact False.elim (hij rfl)

theorem pantsPlanarBasepoint_mem_overlap : pantsPlanarBasepoint ∈ pantsLeftPatch ∩ pantsRightPatch := by
  norm_num [pantsPlanarBasepoint, pantsLeftPatch, pantsRightPatch]

/-- The genuine based van Kampen map on the actual patches is a group isomorphism. -/
def pantsPlanarVanKampenEquiv :
    Monoid.CoprodI (fun i : Fin 2 => FundamentalGroup (pantsAnnularPatch i)
      ⟨pantsPlanarBasepoint, pantsAnnularPatch_contains_overlap i pantsPlanarBasepoint_mem_overlap⟩) ≃*
        FundamentalGroup pantsPlanarRegion pantsPlanarBasepoint :=
  TauCeti.vanKampenWideEquiv pantsAnnularPatch_nhds_cover pantsAnnularPatch_isPathConnected
    pantsPatches_overlap_simplyConnected pantsAnnularPatch_contains_overlap
    pantsAnnularPatch_pairwise_overlap pantsPlanarBasepoint_mem_overlap

/-- The original planar model has a rank-two free fundamental group, without a
freeness or generator certificate as an input. -/
def pantsPlanarFundamentalGroupEquiv :
    FundamentalGroup pantsPlanarRegion pantsPlanarBasepoint ≃* FreeGroup (Fin 2) :=
  pantsPlanarVanKampenEquiv.symm.trans
    ((MulEquiv.coprodICongr fun i =>
      ((pantsAnnularPatchCircleHomotopyEquiv i).fundamentalGroupMulEquiv
        ⟨pantsPlanarBasepoint, pantsAnnularPatch_contains_overlap i pantsPlanarBasepoint_mem_overlap⟩).trans
        ((Circle.fundamentalGroupMulEquiv _).trans FreeGroup.mulEquivIntOfUnique.symm)).trans
      freeGroupEquivCoprodI.symm)

/-- The same computation applies at every actual basepoint of the original pants model. -/
def pantsPlanarFundamentalGroupEquivAt (p : pantsPlanarRegion) :
    FundamentalGroup pantsPlanarRegion p ≃* FreeGroup (Fin 2) := by
  let : PathConnectedSpace pantsPlanarRegion :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pantsPlanarRegion
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected p pantsPlanarBasepoint).trans
    pantsPlanarFundamentalGroupEquiv

end LowDimensionalTopology.Geometry.Surfaces
