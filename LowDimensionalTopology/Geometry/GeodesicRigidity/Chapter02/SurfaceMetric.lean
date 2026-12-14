module

public import LowDimensionalTopology.External.TauCeti.Topology.MetricSpace.Orbit.Quotient
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.Closed
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneUniformization
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Quotient

/-! # The hyperbolic metric of the original uniformized surface -/

public section
noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
namespace HyperbolicSurfaceModel

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)

/-- The full matrix stabilizer of the model's actual half-plane covering map. -/
@[expose] def halfPlaneDeckGroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  M.exists_halfPlaneCover_uniformization.choose

theorem mem_halfPlaneDeckGroup (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    A ∈ M.halfPlaneDeckGroup ↔ ∀ z : ℍ, M.halfPlaneCover (A • z) = M.halfPlaneCover z :=
  M.exists_halfPlaneCover_uniformization.choose_spec.1 A

theorem halfPlaneCover_eq_iff_exists_deck (z w : ℍ) :
    M.halfPlaneCover z = M.halfPlaneCover w ↔ ∃ g : M.halfPlaneDeckGroup, g • z = w := by
  let := R.toRiemannAtlas.toChartedSpace
  have h := M.exists_halfPlaneCover_uniformization.choose_spec.2.2.2.2 z w
  constructor
  · intro hzw
    obtain ⟨A, hA, hAz⟩ := h.mp hzw
    exact ⟨⟨A, hA⟩, hAz⟩
  · rintro ⟨g, hg⟩
    exact h.mpr ⟨g.val, g.property, hg⟩

theorem halfPlaneCover_fiber_eq_orbit (w : ℍ) :
    M.halfPlaneCover ⁻¹' {M.halfPlaneCover w} = MulAction.orbit M.halfPlaneDeckGroup w := by
  ext z
  change M.halfPlaneCover z = M.halfPlaneCover w ↔ z ∈ MulAction.orbit M.halfPlaneDeckGroup w
  exact eq_comm.trans ((M.halfPlaneCover_eq_iff_exists_deck w z).trans MulAction.mem_orbit_iff.symm)

local instance matrixSubgroupIsometric (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) :
    IsIsometricSMul Γ ℍ :=
  ⟨fun g => isometry_smul ℍ g.val⟩

abbrev OrbitSpace := MulAction.orbitRel.Quotient M.halfPlaneDeckGroup ℍ

@[expose] def orbitHomeomorph : M.OrbitSpace ≃ₜ X := by
  let p : C(ℍ, X) := ⟨M.halfPlaneCover, M.halfPlaneCover_covering.continuous⟩
  have hp : Topology.IsQuotientMap p :=
    M.halfPlaneCover_covering.isQuotientMap M.halfPlaneCover_surjective
  have hrel (z w : ℍ) : MulAction.orbitRel M.halfPlaneDeckGroup ℍ z w ↔ Setoid.ker p z w :=
    (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff).trans
      ((M.halfPlaneCover_eq_iff_exists_deck w z).symm.trans eq_comm)
  exact (Homeomorph.Quotient.congrRight hrel).trans hp.homeomorph

private theorem orbitHomeomorph_symm_cover (z : ℍ) :
    M.orbitHomeomorph.symm (M.halfPlaneCover z) = (⟦z⟧ : M.OrbitSpace) := by
  apply M.orbitHomeomorph.symm_apply_eq.mpr
  rfl

abbrev orbitMetricSpace : MetricSpace M.OrbitSpace := by
  letI : T2Space X := R.t2Space
  letI : T0Space M.OrbitSpace := M.orbitHomeomorph.symm.t0Space
  exact MetricSpace.ofT0PseudoMetricSpace M.OrbitSpace

/-- The hyperbolic metric on the given surface with its original topology. -/
@[expose, instance_reducible] def metricSpace : MetricSpace X := by
  letI : MetricSpace M.OrbitSpace := M.orbitMetricSpace
  exact M.orbitHomeomorph.symm.isEmbedding.comapMetricSpace _

@[expose] def distance (x y : X) : ℝ := M.metricSpace.dist x y

private theorem distance_halfPlaneCover_eq_quotient (z w : ℍ) :
    M.distance (M.halfPlaneCover z) (M.halfPlaneCover w) =
      dist (⟦z⟧ : M.OrbitSpace) ⟦w⟧ := by
  change dist (M.orbitHomeomorph.symm (M.halfPlaneCover z))
    (M.orbitHomeomorph.symm (M.halfPlaneCover w)) = _
  rw [M.orbitHomeomorph_symm_cover, M.orbitHomeomorph_symm_cover]

theorem distance_halfPlaneCover (z w : ℍ) :
    M.distance (M.halfPlaneCover z) (M.halfPlaneCover w) =
      ⨅ g : M.halfPlaneDeckGroup, dist z (g • w) :=
  (M.distance_halfPlaneCover_eq_quotient z w).trans
    (MulAction.orbitRel.Quotient.dist_mk_mk (G := M.halfPlaneDeckGroup) z w)

theorem distance_from_halfPlaneCover_eq_infDist (z : ℍ) (y : X) :
    M.distance (M.halfPlaneCover z) y = Metric.infDist z (M.halfPlaneCover ⁻¹' {y}) := by
  obtain ⟨w, rfl⟩ := M.halfPlaneCover_surjective y
  rw [M.distance_halfPlaneCover_eq_quotient, MulAction.orbitRel.Quotient.dist_mk_mk_eq_infDist,
    M.halfPlaneCover_fiber_eq_orbit]

theorem distance_halfPlaneCover_le (z w : ℍ) :
    M.distance (M.halfPlaneCover z) (M.halfPlaneCover w) ≤ dist z w := by
  rw [M.distance_from_halfPlaneCover_eq_infDist]
  exact Metric.infDist_le_dist_of_mem (show w ∈ M.halfPlaneCover ⁻¹' {M.halfPlaneCover w} from rfl)

theorem exists_distance_realizing_halfPlane_lift (z : ℍ) (y : X) :
    ∃ w : ℍ, M.halfPlaneCover w = y ∧ M.distance (M.halfPlaneCover z) y = dist z w := by
  let : T2Space X := R.t2Space
  have hclosed : IsClosed (M.halfPlaneCover ⁻¹' {y}) :=
    isClosed_singleton.preimage M.halfPlaneCover_covering.continuous
  obtain ⟨w₀, hw₀⟩ := M.halfPlaneCover_surjective y
  have hne : (M.halfPlaneCover ⁻¹' {y}).Nonempty := ⟨w₀, hw₀⟩
  obtain ⟨w, hw, hdist⟩ := hclosed.exists_infDist_eq_dist hne z
  exact ⟨w, hw, (M.distance_from_halfPlaneCover_eq_infDist z y).trans hdist⟩

end HyperbolicSurfaceModel

/-- The original hyperbolic metric of a closed Riemann surface with its specified hyperbolic model. -/
@[expose, instance_reducible]
def ClosedHyperbolicSurface.metricSpace {X : Type*} [TopologicalSpace X]
    (S : ClosedHyperbolicSurface X) : MetricSpace X :=
  S.model.metricSpace

end LowDimensionalTopology.Geometry.Surfaces
