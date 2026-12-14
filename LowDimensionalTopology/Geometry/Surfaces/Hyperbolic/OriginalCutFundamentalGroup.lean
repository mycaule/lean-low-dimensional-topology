/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsHomotopyEuler
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutUniformCompletion
public import LowDimensionalTopology.External.DifferentialGeometry.CompactFundamentalGroup
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-! # Finite generation for the actual compact cut and its interior

The finite local-cover argument of DifferentialGeometry applies to the
actual compact half-space-charted cut. The previously produced inclusion
homotopy equivalence transfers finite generation to the original component.
Neither a pants type nor a presentation of its fundamental group is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Metric

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

private theorem halfSpace_stronglyLocallyContractible :
    StronglyLocallyContractibleSpace (EuclideanHalfSpace 2) := by
  let : MetricSpace (EuclideanHalfSpace 2) := Subtype.metricSpace
  apply StronglyLocallyContractibleSpace.of_bases (fun x : EuclideanHalfSpace 2 => nhds_basis_ball)
  intro x r hr
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0} ∩ ball x.val r
  let : ContractibleSpace A := (EuclideanHalfSpace.convex.inter (convex_ball x.val r)).contractibleSpace
    ⟨x.val, x.property, mem_ball_self hr⟩
  let e : (ball x r) ≃ₜ A :=
    { toFun := fun y => ⟨y.val.val, y.val.property, y.property⟩
      invFun := fun y => ⟨⟨y.val, y.property.1⟩, y.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.contractibleSpace

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (P : Set X) (hP : P ∈ geodesicComplementComponents L)
  (s : M.discCover ⁻¹' P) (hcompact : IsCompact (closure P))

include hL hdis hgeo hP hcompact

/-- Finite generation of the fundamental group of the same literal
compact completed cut, from its actual local charts. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_fundamentalGroup_fg
    (W : HubbardCutCompletion M P s) (x : HubbardCut M P s) :
    Group.FG (FundamentalGroup (HubbardCut M P s) x) := by
  let := W.cutMetric
  let := M.geodesicComplementCut_compactSpace P s L hL hdis hgeo hP hcompact
  let := M.geodesicComplementCut_chartedSpace L hL hdis hgeo P hP s
  let := halfSpace_stronglyLocallyContractible
  let := GC.Topology.charted_stronglyLocallyContractible (EuclideanHalfSpace 2) (HubbardCut M P s)
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _, hq⟩ := hgeo C hC
    exact ⟨q, hq⟩
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hL hgeo' P hP
  let : ConnectedSpace (HubbardCut M P s) := hubbardCut_connectedSpace M P s hopen hconn
  let : LocallyPathConnectedSpace (HubbardCut M P s) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) (HubbardCut M P s)
  let : PathConnectedSpace (HubbardCut M P s) := .of_locallyPathConnectedSpace
  exact GC.Topology.compact_metric_fundamentalGroup_fg (HubbardCut M P s) x

include s in
/-- The original open component inherits finite generation through the
produced homotopy equivalence whose forward map is its actual inclusion. -/
theorem HyperbolicSurfaceModel.geodesicComplement_fundamentalGroup_fg (x : P) :
    Group.FG (FundamentalGroup P x) := by
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _, hq⟩ := hgeo C hC
    exact ⟨q, hq⟩
  let W := M.geodesicComplementCutCompletion L hL hgeo' P hP s
  let E := M.geodesicComplementCutInteriorHomotopyEquiv L hL hdis hgeo P hP s hcompact W
  let := M.geodesicComplementCut_fundamentalGroup_fg L hL hdis hgeo P hP s hcompact W (E x)
  let F := E.fundamentalGroupMulEquiv x
  exact Group.fg_of_surjective (f := F.symm.toMonoidHom) F.symm.surjective

end LowDimensionalTopology.Geometry.Surfaces
