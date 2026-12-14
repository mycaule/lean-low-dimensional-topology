module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDevelopingHomeomorphism
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.PathMetric
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalMetricNonexpansion
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.NonexpandingRetracts

/-!
# The true original closed half as a convex lift of the actual double

The literal fold is a real nonexpanding retraction. Its actual covering lift
has range exactly the connected preimage component of the same positive
original half. It is genuinely nonexpanding by local inequalities and the
native path-length metric, so that actual component is closed and H-convex.
No convexity or final Nielsen-extension certificate is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] (U : TopologicalSpace.Opens S)

/-- The literal double folds to its actual positive original sheet. -/
def originalBoundaryDoubleFold : C(BoundaryDouble S (U : Set S)ᶜ, BoundaryDouble S (U : Set S)ᶜ) :=
  ⟨fun x => Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, boundaryDoubleBase x),
    continuous_quotient_mk'.comp (continuous_const.prodMk boundaryDoubleBase_continuous)⟩

theorem originalBoundaryDoubleFold_idempotent (x : BoundaryDouble S (U : Set S)ᶜ) :
    originalBoundaryDoubleFold U (originalBoundaryDoubleFold U x) = originalBoundaryDoubleFold U x := rfl

theorem originalBoundaryDoubleFold_fixed_iff (x : BoundaryDouble S (U : Set S)ᶜ) :
    originalBoundaryDoubleFold U x = x ↔
      x ∈ range (fun s : S =>
        (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ)) := by
  constructor
  · intro hx
    exact ⟨boundaryDoubleBase x, hx⟩
  · rintro ⟨s, rfl⟩
    rfl

variable {U} {A : RiemannAtlas U} (input : OriginalGeodesicBoundaryInput U A)

theorem OriginalGeodesicBoundaryInput.doubleFold_lipschitz :
    letI := input.doubleMetric
    LipschitzWith 1 (originalBoundaryDoubleFold U) := by
  let := input.metric.replaceTopology input.topology_eq
  let := input.doubleMetric
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul]
  calc
    dist (originalBoundaryDoubleFold U x) (originalBoundaryDoubleFold U y) =
        dist (boundaryDoubleBase x) (boundaryDoubleBase y) :=
      (input.doubleMetric_sheet_isometry true).dist_eq _ _
    _ ≤ dist x y := input.doubleBase_dist_le x y

theorem OriginalGeodesicBoundaryInput.doubleFoldLift_anchor_exists :
    ∃ a : ℍ, originalBoundaryDoubleFold U (input.doubleHalfPlaneCover a) = input.doubleHalfPlaneCover a := by
  let := input.connected
  let s : S := Classical.choice inferInstance
  obtain ⟨a, ha⟩ := input.doubleHalfPlaneCover_surjective
    (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ)
  exact ⟨a, by rw [ha]; rfl⟩

def OriginalGeodesicBoundaryInput.doubleFoldLiftAnchor : ℍ :=
  Classical.choose input.doubleFoldLift_anchor_exists

theorem OriginalGeodesicBoundaryInput.doubleFoldLiftAnchor_positive :
    originalBoundaryDoubleFold U (input.doubleHalfPlaneCover input.doubleFoldLiftAnchor) =
      input.doubleHalfPlaneCover input.doubleFoldLiftAnchor :=
  Classical.choose_spec input.doubleFoldLift_anchor_exists

/-- The fold is genuinely lifted through the actual universal H² covering,
with an anchor in the same original positive half. -/
theorem OriginalGeodesicBoundaryInput.doubleFoldLift_exists :
    ∃ r : C(ℍ, ℍ), r input.doubleFoldLiftAnchor = input.doubleFoldLiftAnchor ∧
      input.doubleHalfPlaneCover ∘ r = originalBoundaryDoubleFold U ∘ input.doubleHalfPlaneCover := by
  let F : C(ℍ, BoundaryDouble S (U : Set S)ᶜ) := (originalBoundaryDoubleFold U).comp
    ⟨input.doubleHalfPlaneCover, input.doubleHalfPlaneCover_isCoveringMap.continuous⟩
  obtain ⟨r, hr, -⟩ := input.doubleHalfPlaneCover_isCoveringMap.existsUnique_continuousMap_lifts F
    input.doubleFoldLiftAnchor input.doubleFoldLiftAnchor input.doubleFoldLiftAnchor_positive.symm
  exact ⟨r, hr⟩

def OriginalGeodesicBoundaryInput.doubleFoldLift : C(ℍ, ℍ) :=
  Classical.choose input.doubleFoldLift_exists

theorem OriginalGeodesicBoundaryInput.doubleFoldLift_anchor :
    input.doubleFoldLift input.doubleFoldLiftAnchor = input.doubleFoldLiftAnchor :=
  (Classical.choose_spec input.doubleFoldLift_exists).1

theorem OriginalGeodesicBoundaryInput.doubleFoldLift_commutes (z : ℍ) :
    input.doubleHalfPlaneCover (input.doubleFoldLift z) =
      originalBoundaryDoubleFold U (input.doubleHalfPlaneCover z) :=
  congrFun (Classical.choose_spec input.doubleFoldLift_exists).2 z

/-- The full preimage of the same original closed positive half. -/
def OriginalGeodesicBoundaryInput.doublePositiveLiftSet : Set ℍ :=
  {z | originalBoundaryDoubleFold U (input.doubleHalfPlaneCover z) = input.doubleHalfPlaneCover z}

/-- The actual connected lift component containing the constructed original anchor. -/
def OriginalGeodesicBoundaryInput.doubleOriginalLift : Set ℍ :=
  connectedComponentIn input.doublePositiveLiftSet input.doubleFoldLiftAnchor

theorem OriginalGeodesicBoundaryInput.doubleFoldLift_range_subset_positive :
    range input.doubleFoldLift ⊆ input.doublePositiveLiftSet := by
  rintro _ ⟨z, rfl⟩
  change originalBoundaryDoubleFold U (input.doubleHalfPlaneCover (input.doubleFoldLift z)) = _
  rw [input.doubleFoldLift_commutes]
  exact originalBoundaryDoubleFold_idempotent U _

theorem OriginalGeodesicBoundaryInput.doubleFoldLift_range_subset_component :
    range input.doubleFoldLift ⊆ input.doubleOriginalLift := by
  apply (isConnected_range input.doubleFoldLift.continuous).isPreconnected.subset_connectedComponentIn
    (show input.doubleFoldLiftAnchor ∈ range input.doubleFoldLift from
      ⟨input.doubleFoldLiftAnchor, input.doubleFoldLift_anchor⟩)
  exact input.doubleFoldLift_range_subset_positive

theorem OriginalGeodesicBoundaryInput.doubleFoldLift_fixes_component
    (z : ℍ) (hz : z ∈ input.doubleOriginalLift) : input.doubleFoldLift z = z := by
  let K := input.doubleOriginalLift
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  have hanchor : input.doubleFoldLiftAnchor ∈ K := mem_connectedComponentIn input.doubleFoldLiftAnchor_positive
  have heq : (input.doubleFoldLift ∘ (Subtype.val : K → ℍ)) = (Subtype.val : K → ℍ) := by
    refine input.doubleHalfPlaneCover_isCoveringMap.eq_of_comp_eq
      (input.doubleFoldLift.continuous.comp continuous_subtype_val) continuous_subtype_val
      ?_ (⟨input.doubleFoldLiftAnchor, hanchor⟩ : K) ?_
    · funext u
      exact (input.doubleFoldLift_commutes u.val).trans (connectedComponentIn_subset _ _ u.property)
    · exact input.doubleFoldLift_anchor
  exact congrFun heq ⟨z, hz⟩

theorem OriginalGeodesicBoundaryInput.doubleFoldLift_range_eq_component :
    range input.doubleFoldLift = input.doubleOriginalLift := by
  apply subset_antisymm input.doubleFoldLift_range_subset_component
  intro z hz
  exact ⟨z, input.doubleFoldLift_fixes_component z hz⟩

theorem OriginalGeodesicBoundaryInput.doubleFoldLift_idempotent (z : ℍ) :
    input.doubleFoldLift (input.doubleFoldLift z) = input.doubleFoldLift z :=
  input.doubleFoldLift_fixes_component _ (input.doubleFoldLift_range_subset_component ⟨z, rfl⟩)

/-- The actual lifted fold is nonexpanding in the native H² metric.
Only local distance inequalities are used; no local-isometry claim is made. -/
theorem OriginalGeodesicBoundaryInput.doubleFoldLift_lipschitz :
    LipschitzWith 1 input.doubleFoldLift := by
  let := input.doubleMetric
  apply Auxiliary.Topology.local_nonexpansion_lipschitz_of_length_distance
    Hyperbolic.halfPlane_edist_eq_iInf_path_variation
  intro z
  obtain ⟨Ws, hWs, hs⟩ := input.doubleHalfPlaneCover_locally_isometric z
  obtain ⟨Wt, hWt, ht⟩ := input.doubleHalfPlaneCover_locally_isometric (input.doubleFoldLift z)
  refine ⟨Ws ∩ input.doubleFoldLift ⁻¹' Wt,
    inter_mem hWs (input.doubleFoldLift.continuous.continuousAt.preimage_mem_nhds hWt), ?_⟩
  intro u hu v hv
  rw [edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  calc
    dist (input.doubleFoldLift u) (input.doubleFoldLift v) =
        dist (input.doubleHalfPlaneCover (input.doubleFoldLift u))
          (input.doubleHalfPlaneCover (input.doubleFoldLift v)) := (ht _ hu.2 _ hv.2).symm
    _ = dist (originalBoundaryDoubleFold U (input.doubleHalfPlaneCover u))
        (originalBoundaryDoubleFold U (input.doubleHalfPlaneCover v)) := by
      rw [input.doubleFoldLift_commutes u, input.doubleFoldLift_commutes v]
    _ ≤ dist (input.doubleHalfPlaneCover u) (input.doubleHalfPlaneCover v) := by
      simpa only [NNReal.coe_one, one_mul] using
        input.doubleFold_lipschitz.dist_le_mul (input.doubleHalfPlaneCover u) (input.doubleHalfPlaneCover v)
    _ = dist u v := hs _ hu.1 _ hv.1

theorem OriginalGeodesicBoundaryInput.doublePositiveLiftSet_eq_preimage :
    input.doublePositiveLiftSet = input.doubleHalfPlaneCover ⁻¹'
      range (fun s : S =>
        (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ)) := by
  ext z
  exact originalBoundaryDoubleFold_fixed_iff U (input.doubleHalfPlaneCover z)

theorem OriginalGeodesicBoundaryInput.doubleOriginalLift_nonempty :
    input.doubleOriginalLift.Nonempty :=
  ⟨input.doubleFoldLiftAnchor, mem_connectedComponentIn input.doubleFoldLiftAnchor_positive⟩

theorem OriginalGeodesicBoundaryInput.doubleOriginalLift_isClosed :
    IsClosed input.doubleOriginalLift := by
  have heq : input.doubleOriginalLift = {z : ℍ | input.doubleFoldLift z = z} := by
    ext z
    constructor
    · exact input.doubleFoldLift_fixes_component z
    · intro hz
      exact input.doubleFoldLift_range_subset_component ⟨z, hz⟩
  rw [heq]
  exact isClosed_eq input.doubleFoldLift.continuous continuous_id

/-- The connected lift of the same original closed half is truly hyperbolically
convex, by its constructed nonexpanding retraction rather than a convexity field. -/
theorem OriginalGeodesicBoundaryInput.doubleOriginalLift_hConvex :
    Hyperbolic.HConvex input.doubleOriginalLift := by
  rw [← input.doubleFoldLift_range_eq_component]
  exact Hyperbolic.hConvex_range_of_nonexpanding_retraction input.doubleFoldLift
    input.doubleFoldLift_lipschitz input.doubleFoldLift_idempotent

end LowDimensionalTopology.Geometry.Surfaces
