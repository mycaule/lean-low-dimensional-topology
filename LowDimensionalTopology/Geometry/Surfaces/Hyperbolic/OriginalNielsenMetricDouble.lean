module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalBorderedHyperbolicInput
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Double.BoundaryDoubleOpen
public import Mathlib.Topology.MetricSpace.Gluing
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# The actual complete metric double of an original bordered input

The two copies of the same original metric space are glued exactly along
its closed retained boundary. Mathlib's metric gluing supplies isometric
copies, and their complete images cover the gluing. The zero-distance
identifications are exactly the literal boundary-double relation, so the
resulting complete metric induces the given quotient topology. This is a
construction toward an extension, not an assertion that the double itself
is a Nielsen extension.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

section MetricDouble

variable {X : Type*} [MetricSpace X] (B : Set X) [Nonempty B]

abbrev MetricBoundaryDouble : Type _ :=
  Metric.GlueSpace (Φ := (Subtype.val : B → X)) (Ψ := (Subtype.val : B → X))
    isometry_subtype_coe isometry_subtype_coe

def metricBoundaryDoubleLeft (x : X) : MetricBoundaryDouble B :=
  Metric.toGlueL isometry_subtype_coe isometry_subtype_coe x

def metricBoundaryDoubleRight (x : X) : MetricBoundaryDouble B :=
  Metric.toGlueR isometry_subtype_coe isometry_subtype_coe x

theorem metricBoundaryDoubleLeft_isometry : Isometry (metricBoundaryDoubleLeft B) :=
  Metric.toGlueL_isometry isometry_subtype_coe isometry_subtype_coe

theorem metricBoundaryDoubleRight_isometry : Isometry (metricBoundaryDoubleRight B) :=
  Metric.toGlueR_isometry isometry_subtype_coe isometry_subtype_coe

theorem metricBoundaryDouble_range :
    range (metricBoundaryDoubleLeft B) ∪ range (metricBoundaryDoubleRight B) = univ := by
  apply eq_univ_iff_forall.mpr
  intro z
  induction z using Quotient.inductionOn with
  | h z =>
    cases z with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr x => exact Or.inr ⟨x, rfl⟩

instance metricBoundaryDouble_complete [CompleteSpace X] : CompleteSpace (MetricBoundaryDouble B) := by
  apply completeSpace_of_isComplete_univ
  rw [← metricBoundaryDouble_range B]
  exact (metricBoundaryDoubleLeft_isometry B).isUniformInducing.isComplete_range.union
    (metricBoundaryDoubleRight_isometry B).isUniformInducing.isComplete_range

theorem metricBoundaryDouble_left_eq_right_iff (hB : IsClosed B) (x y : X) :
    metricBoundaryDoubleLeft B x = metricBoundaryDoubleRight B y ↔ x = y ∧ x ∈ B := by
  constructor
  · intro he
    have hz : dist (metricBoundaryDoubleLeft B x) (metricBoundaryDoubleRight B y) = 0 :=
      dist_eq_zero.mpr he
    change (⨅ b : B, dist x b.val + dist y b.val) + 0 = 0 at hz
    rw [add_zero] at hz
    have hdist : dist x y ≤ ⨅ b : B, dist x b.val + dist y b.val := by
      apply le_ciInf
      intro b
      simpa only [dist_comm y b.val] using dist_triangle x b.val y
    have hxy : x = y := dist_eq_zero.mp (le_antisymm (hz ▸ hdist) dist_nonneg)
    have hInf : Metric.infDist x B ≤ ⨅ b : B, dist x b.val + dist y b.val := by
      apply le_ciInf
      intro b
      exact (Metric.infDist_le_dist_of_mem b.property).trans (le_add_of_nonneg_right dist_nonneg)
    have hxB := (hB.mem_iff_infDist_zero
      (show B.Nonempty from ⟨(Classical.arbitrary B).val, (Classical.arbitrary B).property⟩)).mpr
      (le_antisymm (hz ▸ hInf) Metric.infDist_nonneg)
    exact ⟨hxy, hxB⟩
  · rintro ⟨rfl, hx⟩
    exact congrFun (Metric.toGlue_commute isometry_subtype_coe isometry_subtype_coe) (⟨x, hx⟩ : B)

/-- The two genuine copies map to the metric gluing, with exactly the prescribed boundary
identifications. -/
def metricBoundaryDoubleMap (p : Bool × X) : MetricBoundaryDouble B :=
  if p.1 then metricBoundaryDoubleLeft B p.2 else metricBoundaryDoubleRight B p.2

theorem metricBoundaryDoubleMap_continuous : Continuous (metricBoundaryDoubleMap B) := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  cases b
  · exact (metricBoundaryDoubleRight_isometry B).continuous
  · exact (metricBoundaryDoubleLeft_isometry B).continuous

theorem metricBoundaryDoubleMap_eq_iff (hB : IsClosed B) (p q : Bool × X) :
    metricBoundaryDoubleMap B p = metricBoundaryDoubleMap B q ↔ boundaryDoubleSetoid X B p q := by
  rcases p with ⟨b, x⟩
  rcases q with ⟨c, y⟩
  cases b <;> cases c
  · change metricBoundaryDoubleRight B x = metricBoundaryDoubleRight B y ↔ x = y ∧ (false = false ∨ x ∈ B)
    simp only [(metricBoundaryDoubleRight_isometry B).injective.eq_iff, true_or, and_true]
  · change metricBoundaryDoubleRight B x = metricBoundaryDoubleLeft B y ↔ x = y ∧ (false = true ∨ x ∈ B)
    rw [eq_comm, metricBoundaryDouble_left_eq_right_iff B hB]
    simp only [Bool.false_eq_true, false_or]
    exact ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩
  · change metricBoundaryDoubleLeft B x = metricBoundaryDoubleRight B y ↔ x = y ∧ (true = false ∨ x ∈ B)
    rw [metricBoundaryDouble_left_eq_right_iff B hB]
    simp only [Bool.true_eq_false, false_or]
  · change metricBoundaryDoubleLeft B x = metricBoundaryDoubleLeft B y ↔ x = y ∧ (true = true ∨ x ∈ B)
    simp only [(metricBoundaryDoubleLeft_isometry B).injective.eq_iff, true_or, and_true]

theorem metricBoundaryDoubleMap_surjective : Function.Surjective (metricBoundaryDoubleMap B) := by
  intro z
  have hz : z ∈ range (metricBoundaryDoubleLeft B) ∪ range (metricBoundaryDoubleRight B) :=
    metricBoundaryDouble_range B ▸ mem_univ z
  rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨(true, x), rfl⟩
  · exact ⟨(false, x), rfl⟩

theorem metricBoundaryDoubleMap_isClosedMap [CompleteSpace X] : IsClosedMap (metricBoundaryDoubleMap B) := by
  intro C hC
  have himage : metricBoundaryDoubleMap B '' C =
      metricBoundaryDoubleLeft B '' (Prod.mk true ⁻¹' C) ∪
        metricBoundaryDoubleRight B '' (Prod.mk false ⁻¹' C) := by
    ext z
    constructor
    · rintro ⟨⟨b, x⟩, hx, rfl⟩
      cases b
      · exact Or.inr ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨(true, x), hx, rfl⟩
      · exact ⟨(false, x), hx, rfl⟩
  rw [himage]
  exact ((metricBoundaryDoubleLeft_isometry B).isClosedEmbedding.isClosedMap _
    (hC.preimage (continuous_const.prodMk continuous_id))).union
    ((metricBoundaryDoubleRight_isometry B).isClosedEmbedding.isClosedMap _
      (hC.preimage (continuous_const.prodMk continuous_id)))

/-- The literal pointwise double has exactly the metric gluing topology. -/
def boundaryDoubleMetricHomeomorph [CompleteSpace X] (hB : IsClosed B) :
    BoundaryDouble X B ≃ₜ MetricBoundaryDouble B := by
  let q : C(Bool × X, MetricBoundaryDouble B) :=
    ⟨metricBoundaryDoubleMap B, metricBoundaryDoubleMap_continuous B⟩
  have hq : IsQuotientMap q := (metricBoundaryDoubleMap_isClosedMap B).isQuotientMap
    (metricBoundaryDoubleMap_continuous B) (metricBoundaryDoubleMap_surjective B)
  exact (Homeomorph.Quotient.congrRight (fun p q => (metricBoundaryDoubleMap_eq_iff B hB p q).symm)).trans
    hq.homeomorph


/-- The metric on the literal double is induced by the actual metric gluing. -/
@[instance_reducible]
def boundaryDoubleMetric [CompleteSpace X] (hB : IsClosed B) : MetricSpace (BoundaryDouble X B) :=
  (boundaryDoubleMetricHomeomorph B hB).isEmbedding.comapMetricSpace _

theorem boundaryDoubleMetric_topology [CompleteSpace X] (hB : IsClosed B) :
    (boundaryDoubleMetric B hB).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (BoundaryDouble X B)) := rfl

theorem boundaryDoubleMetric_complete [CompleteSpace X] (hB : IsClosed B) :
    @CompleteSpace (BoundaryDouble X B) (boundaryDoubleMetric B hB).toUniformSpace := by
  let := boundaryDoubleMetric B hB
  let e := boundaryDoubleMetricHomeomorph B hB
  have hi : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  exact hi.isUniformInducing.completeSpace (by rw [e.surjective.range_eq]; exact isComplete_univ)

theorem boundaryDoubleMetric_sheet_isometry [CompleteSpace X] (hB : IsClosed B) (b : Bool) :
    let := boundaryDoubleMetric B hB
    Isometry (β := BoundaryDouble X B) (fun x : X => Quotient.mk (boundaryDoubleSetoid X B) (b, x)) := by
  let := boundaryDoubleMetric B hB
  apply Isometry.of_dist_eq
  intro x y
  cases b
  · exact (metricBoundaryDoubleRight_isometry B).dist_eq x y
  · exact (metricBoundaryDoubleLeft_isometry B).dist_eq x y

end MetricDouble

variable {S : Type} [tS : TopologicalSpace S]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}

/-- The actual complete metric on the pointwise double of this same original
bordered input, glued exactly along its retained boundary. -/
@[instance_reducible]
def OriginalGeodesicBoundaryInput.doubleMetric
    (input : OriginalGeodesicBoundaryInput U A) : MetricSpace (BoundaryDouble S (U : Set S)ᶜ) := by
  let := input.metric.replaceTopology input.topology_eq
  let : CompleteSpace S := by
    change @CompleteSpace S (input.metric.replaceTopology input.topology_eq).toUniformSpace
    exact (congrArg (fun m : MetricSpace S => @CompleteSpace S m.toUniformSpace)
      (MetricSpace.replaceTopology_eq input.metric input.topology_eq)).mpr input.complete
  let : Nonempty {s : S // s ∉ U} := input.boundary_nonempty.to_subtype
  exact boundaryDoubleMetric (U : Set S)ᶜ U.isOpen.isClosed_compl

theorem OriginalGeodesicBoundaryInput.doubleMetric_complete
    (input : OriginalGeodesicBoundaryInput U A) :
    @CompleteSpace (BoundaryDouble S (U : Set S)ᶜ) input.doubleMetric.toUniformSpace := by
  let := input.metric.replaceTopology input.topology_eq
  let : CompleteSpace S := by
    change @CompleteSpace S (input.metric.replaceTopology input.topology_eq).toUniformSpace
    exact (congrArg (fun m : MetricSpace S => @CompleteSpace S m.toUniformSpace)
      (MetricSpace.replaceTopology_eq input.metric input.topology_eq)).mpr input.complete
  let : Nonempty {s : S // s ∉ U} := input.boundary_nonempty.to_subtype
  exact boundaryDoubleMetric_complete (U : Set S)ᶜ U.isOpen.isClosed_compl

theorem OriginalGeodesicBoundaryInput.doubleMetric_topology
    (input : OriginalGeodesicBoundaryInput U A) :
    input.doubleMetric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (BoundaryDouble S (U : Set S)ᶜ)) := by
  rfl

theorem OriginalGeodesicBoundaryInput.doubleMetric_sheet_isometry
    (input : OriginalGeodesicBoundaryInput U A) (b : Bool) :
    let := input.metric.replaceTopology input.topology_eq
    let := input.doubleMetric
    Isometry (β := BoundaryDouble S (U : Set S)ᶜ) (fun s : S =>
      Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s)) := by
  let := input.metric.replaceTopology input.topology_eq
  let : CompleteSpace S := by
    change @CompleteSpace S (input.metric.replaceTopology input.topology_eq).toUniformSpace
    exact (congrArg (fun m : MetricSpace S => @CompleteSpace S m.toUniformSpace)
      (MetricSpace.replaceTopology_eq input.metric input.topology_eq)).mpr input.complete
  let : Nonempty {s : S // s ∉ U} := input.boundary_nonempty.to_subtype
  exact boundaryDoubleMetric_sheet_isometry (U : Set S)ᶜ U.isOpen.isClosed_compl b

end LowDimensionalTopology.Geometry.Surfaces
