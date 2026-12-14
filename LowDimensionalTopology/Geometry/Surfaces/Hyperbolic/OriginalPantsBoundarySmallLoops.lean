/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryPeriodLoops
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.CanonicalRegion.AxisPeriodDistancePath
public import Mathlib.Topology.MetricSpace.Thickening
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric
public import Mathlib.Algebra.Field.Periodic
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryStabilizers
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCore
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryStabilizers

/-!
# Full original cuff periods in arbitrarily small actual neighbourhoods

For every neighbourhood of the whole original simple cuff, the compact actual
trace has a uniform thickening inside it in the unchanged original surface
metric. An actual axis point in the chosen component's closure gives a point
on that same interior side at arbitrarily small native axis distance. The
same full-period connector keeps that exact distance and remains in the same
component. The original cover's metric inequality then places its entire
projected loop in the prescribed neighbourhood.

The connector lift computes the loop's literal original-cover monodromy as
the same original full period, in the same exact stabilizer. Adjacency means
the actual closure intersects the actual period axis; no model-side,
nearby-loop holonomy, or additional collar certificate is supplied.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap Metric
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X)

/-- Computing the literal original restricted-cover monodromy of an actual
native connector in the same chosen component. -/
theorem originalPants_period_monodromy_of_native_path
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w)
    (hC : (A • · : ℍ → ℍ) '' connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      (discToHalfPlane (discFiniteHomeomorph z.val)) =
        connectedComponentIn (M.halfPlaneCover ⁻¹' P)
          (discToHalfPlane (discFiniteHomeomorph z.val)))
    (v : ℍ) (hv : v ∈ connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      (discToHalfPlane (discFiniteHomeomorph z.val)))
    (γ : Path v (A • v))
    (hγ : ∀ t, γ t ∈ connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      (discToHalfPlane (discFiniteHomeomorph z.val))) :
    ∃ a : pantsNielsenLiftCarrier M P z,
    ∃ k : pantsNielsenStabilizer M P z,
      a.val = (discFiniteHomeomorph.symm (halfPlaneToDisc v)).val ∧
      k.val = cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∧
      ∃ β : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a),
        (∀ t, (β t).val = M.halfPlaneCover (γ t)) ∧
        pantsOriginalLiftFundamentalGroupEquiv M P z hP a
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) = MulOpposite.op k := by
  let E := pantsBoundaryCoordinate
  let y : M.halfPlaneCover ⁻¹' P := ⟨E.symm z.val, by
    change M.discCover (E (E.symm z.val)) ∈ P
    rw [E.apply_symm_apply]
    exact z.property⟩
  have hK := cayley_deck_mem_pantsStabilizer_of_component_image M P z A hdeck hC
  let k : pantsNielsenStabilizer M P z := ⟨_, hK⟩
  let : MulAction (pantsNielsenStabilizer M P z) (pantsNielsenLiftCarrier M P z) :=
    mobiusDomainAction (pantsOriginalLiftDomain M P z hP)
  have hdisc (w : ℍ) (hw : w ∈ connectedComponentIn (M.halfPlaneCover ⁻¹' P) y.val) :
      E w ∈ connectedComponentIn (M.discCover ⁻¹' P) z.val := by
    rw [← pantsHalfPlane_component_cayley_image M P z]
    exact ⟨w, hw, rfl⟩
  let a : pantsNielsenLiftCarrier M P z := ⟨(E v).val, E v, hdisc v hv, rfl⟩
  let Γ : Path a (k • a) :=
    { toFun t := ⟨(E (γ t)).val, E (γ t), hdisc (γ t) (hγ t), rfl⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by change (E (γ 0)).val = (E v).val; rw [γ.source])
      target' := Subtype.ext (by
        change (E (γ 1)).val = (cayleyMobius * realSLMobius A * cayleyMobius⁻¹).val (E v).val
        rw [γ.target]
        exact (pantsBoundaryCoordinate_smul A v).symm) }
  have hp := pantsOriginalLiftProjection_isQuotientCoveringMap M P z hP
  let β : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a) :=
    (Γ.map hp.continuous).cast rfl (hp.map_smul (e := a) k).symm
  refine ⟨a, k, rfl, rfl, β, fun _ => rfl, ?_⟩
  let := hP.liftCarrier_simplyConnected M P z
  change hp.fundamentalGroupToMulOpposite ⟨a, rfl⟩
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) = MulOpposite.op k
  exact hp.fundamentalGroupToMulOpposite_apply_mk_eq
    (Γ := Γ.toContinuousMap) rfl Γ.source Γ.target

/-- Every neighbourhood of the whole actual original cuff contains a genuine
interior full-period loop on each actually adjacent chosen-lift side. Its
monodromy remains precisely the same original full covering period. -/
theorem IsHyperbolicPairOfPants.exists_arbitrarily_small_boundary_period_loops
    (hP : IsHyperbolicPairOfPants M P) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {x : X} (hx : x ∈ frontier P)
    (htrace : range q.curve = connectedComponentIn (frontier P) x) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2),
      LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      range q.curve = M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier ∧
      ∀ z : M.discCover ⁻¹' P,
        (closure (connectedComponentIn (M.halfPlaneCover ⁻¹' P)
          (discToHalfPlane (discFiniteHomeomorph z.val))) ∩ (hHyperbolicAxis A hA ht).carrier).Nonempty →
        ∀ O : Set X, IsOpen O → range q.curve ⊆ O →
        ∃ a : pantsNielsenLiftCarrier M P z,
        ∃ k : pantsNielsenStabilizer M P z,
          k.val = cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∧
          ∃ β : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a),
            (∀ t, (β t).val ∈ O) ∧
            pantsOriginalLiftFundamentalGroupEquiv M P z hP a
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) = MulOpposite.op k := by
  obtain ⟨A, hA, ht, hdeck, hcov, haxis, _hopen, _hsub, hstrip⟩ :=
    hP.exists_boundary_canonical_strip q hq hx htrace
  refine ⟨A, hA, ht, hcov, haxis, ?_⟩
  intro z hmeet O hO hqO
  let := M.metricSpace
  have hcompact : IsCompact (range q.curve) := by
    rw [← q.periodic.image_Icc (by norm_num : (0 : ℝ) < 1) (0 : ℝ)]
    exact isCompact_Icc.image q.continuous
  obtain ⟨δ, hδ, hδO⟩ := hcompact.exists_thickening_subset_open hO hqO
  let E := pantsBoundaryCoordinate
  let y : M.halfPlaneCover ⁻¹' P := ⟨E.symm z.val, by
    change M.discCover (E (E.symm z.val)) ∈ P
    rw [E.apply_symm_apply]
    exact z.property⟩
  let V := M.halfPlaneCover ⁻¹' P
  let C := connectedComponentIn V y.val
  let L := hHyperbolicAxis A hA ht
  obtain ⟨r, hr, hwidth⟩ := hCanonicalRegion_hyperbolic_strip A hA ht
  obtain ⟨u, huC, huL⟩ := hmeet
  have huDist : L.pointDist u = 0 := Metric.infDist_zero_of_mem huL
  let B : Set ℍ := {w | L.pointDist w < min δ r}
  have hB : IsOpen B := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have huB : u ∈ B := by change L.pointDist u < min δ r; rw [huDist]; exact lt_min hδ hr
  obtain ⟨v, hvB, hvC⟩ := mem_closure_iff.mp huC B hB huB
  change L.pointDist v < min δ r at hvB
  have hvN : v ∈ hCanonicalRegion A := by
    rw [hwidth]
    exact lt_of_lt_of_le hvB (min_le_right _ _)
  have hC := isolated_boundary_period_component hP.1 A hA ht hdeck hstrip y ⟨v, hvN, hvC⟩
  have hV : IsOpen V := hP.1.preimage M.halfPlaneCover_covering.continuous
  have hfront : M.halfPlaneCover ⁻¹' frontier P = frontier V :=
    M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous P
  have hvV : v ∈ V := connectedComponentIn_subset V y.val hvC
  have hvL : v ∉ L.carrier := by
    intro he
    have hvF := hfront ▸ ((Set.ext_iff.mp hstrip v).mpr he).2
    rw [hV.frontier_eq] at hvF
    exact hvF.2 hvV
  obtain ⟨γ, hγDist, hγL⟩ := hHyperbolic_axis_distance_period_path A hA ht v
  have hγN (t : I) : γ t ∈ hCanonicalRegion A := by
    rw [hwidth]
    change L.pointDist (γ t) < r
    rw [hγDist]
    exact lt_of_lt_of_le hvB (min_le_right _ _)
  have havoid : range γ ⊆ (frontier V)ᶜ := by
    rintro _ ⟨t, rfl⟩ htF
    apply hvL
    apply (hγL t).mp
    rw [← hstrip]
    exact ⟨hγN t, hfront.symm ▸ htF⟩
  have hstay : range γ ⊆ connectedComponentIn (frontier V)ᶜ v :=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ havoid
  have hγC (t : I) : γ t ∈ C := by
    have hh := hstay (mem_range_self t)
    rw [← connectedComponentIn_open_eq_compl_frontier hV hvV,
      ← connectedComponentIn_eq hvC] at hh
    exact hh
  obtain ⟨a, k, _ha, hk, β, hβ, hmon⟩ :=
    originalPants_period_monodromy_of_native_path M P hP z A hdeck hC v hvC γ hγC
  refine ⟨a, k, hk, β, ?_, hmon⟩
  intro t
  apply hδO
  apply Metric.mem_thickening_iff.mpr
  refine ⟨M.halfPlaneCover (L.orthogonalFoot (γ t)), ?_, ?_⟩
  · rw [haxis]
    exact ⟨L.orthogonalFoot (γ t), L.orthogonalFoot_mem _, rfl⟩
  · calc
      dist (β t).val (M.halfPlaneCover (L.orthogonalFoot (γ t))) =
          M.distance (M.halfPlaneCover (γ t)) (M.halfPlaneCover (L.orthogonalFoot (γ t))) := by rw [hβ]; rfl
      _ ≤ dist (γ t) (L.orthogonalFoot (γ t)) := M.distance_halfPlaneCover_le _ _
      _ = L.pointDist (γ t) := (L.pointDist_eq_orthogonalFoot _).symm
      _ = L.pointDist v := hγDist t
      _ < δ := lt_of_lt_of_le hvB (min_le_left _ _)

end LowDimensionalTopology.Geometry.Surfaces
