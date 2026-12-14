/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsHomotopyEuler
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NegativeEulerNonElementary
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOpenCover
public import LowDimensionalTopology.External.TauCeti.Topology.CWComplex.Classical.Circle
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MayerVietoris

/-!
# The actual original pants piece has Euler characteristic minus one

The two genuine annular patches of the given planar pants have circle
homotopy type, and their actual overlap is convex and contractible.
Mayer--Vietoris gives Euler characteristic minus one. For an actual finite
geodesic-cut pants piece, all CW-type hypotheses are produced from its own
literal compact completion; that same completion also has Euler minus one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

/-- The original planar pants has Euler characteristic minus one whenever
its genuine finite CW type is available. -/
theorem pantsPlanarRegion_eulerChar (hCW : TauCeti.FiniteCWType pantsPlanarRegion) :
    @TauCeti.eulerChar pantsPlanarRegion _ hCW = -1 := by
  let := hCW
  let : TauCeti.FiniteCWType pantsLeftPatch := pantsLeftPatchCircleHomotopyEquiv.finiteCWType
  let : TauCeti.FiniteCWType pantsRightPatch := pantsRightPatchCircleHomotopyEquiv.finiteCWType
  let : ContractibleSpace pantsOverlapPlane := pantsOverlapPlane_convex.contractibleSpace
    ⟨0, by norm_num [pantsOverlapPlane]⟩
  let E : ↥(pantsLeftPatch ∩ pantsRightPatch) ≃ₜ pantsOverlapPlane :=
    ((IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : pantsPlanarRegion → ℂ)).homeomorphImage
      (pantsLeftPatch ∩ pantsRightPatch)).trans (Homeomorph.setCongr pantsOverlapPlane_image)
  let : ContractibleSpace ↥(pantsLeftPatch ∩ pantsRightPatch) := E.contractibleSpace
  have hχ := TauCeti.eulerChar_add_eulerChar_inter_of_union_eq_univ
    pantsLeftPatch_isOpen pantsRightPatch_isOpen pantsPatches_cover
  rw [eulerChar_eq_zero_of_circleHomotopyEquiv pantsLeftPatchCircleHomotopyEquiv,
    eulerChar_eq_zero_of_circleHomotopyEquiv pantsRightPatchCircleHomotopyEquiv,
    TauCeti.eulerChar_of_contractibleSpace (X := ↥(pantsLeftPatch ∩ pantsRightPatch))] at hχ
  linarith

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (P : Set X) (hP : P ∈ geodesicComplementComponents L)
  (hpants : IsHyperbolicPairOfPants M P)

include hL hdis hgeo hP hpants in
/-- An actual original geodesic-cut piece recognized as pants has Euler
characteristic minus one, with its finite CW type produced internally. -/
theorem HyperbolicSurfaceModel.geodesicComplement_pants_eulerChar :
    let _ := M.geodesicComplement_finiteCWType L hL hdis hgeo P hP hpants.2.1
    TauCeti.eulerChar P = -1 := by
  let := M.geodesicComplement_finiteCWType L hL hdis hgeo P hP hpants.2.1
  let E : P ≃ₜ pantsPlanarRegion := hpants.2.2.1.some
  let := E.symm.finiteCWType
  change TauCeti.eulerChar P = -1
  rw [E.eulerChar_eq, pantsPlanarRegion_eulerChar inferInstance]

/-- The same literal actual completed pants piece has Euler
characteristic minus one. No independent CW or Euler certificate is assumed. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_pants_eulerChar
    (s : M.discCover ⁻¹' P) (W : HubbardCutCompletion M P s) :
    let _ := M.geodesicComplementCut_finiteCWType L hL hdis hgeo P hP s hpants.2.1
    TauCeti.eulerChar (HubbardCut M P s) = -1 := by
  let := M.geodesicComplement_finiteCWType L hL hdis hgeo P hP hpants.2.1
  let := M.geodesicComplementCut_finiteCWType L hL hdis hgeo P hP s hpants.2.1
  exact (M.geodesicComplementCut_eulerChar_eq L hL hdis hgeo P hP s hpants.2.1 W).symm.trans
    (M.geodesicComplement_pants_eulerChar L hL hdis hgeo P hP hpants)

end LowDimensionalTopology.Geometry.Surfaces
