module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HyperbolicPairOfPants
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCollarDisjoint

/-! Genuine original collars isolate the ambient frontier components of an
original hyperbolic pair of pants. Compactness then proves finiteness of that
ambient component family, without identifying it with the three intrinsic
cuff copies (two such copies can have the same ambient image). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R}

/-- Every positive-radius original intrinsic tube is genuinely open. -/
theorem OriginalClosedGeodesic.isOpen_tubularNeighborhood
    (q : OriginalClosedGeodesic M) (a : ℝ) (ha : 0 < a) :
    IsOpen (q.tubularNeighborhood a) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  rw [q.tubularNeighborhood_eq_axisTube_image_of_covers hp A hAΓ hA ht hcov a ha]
  apply M.halfPlaneCover_covering.isOpenMap
  exact isOpen_lt (Metric.continuous_infDist_pt _) continuous_const

/-- The same original trace lies in each of its positive-radius tubes. -/
theorem OriginalClosedGeodesic.trace_subset_tubularNeighborhood
    (q : OriginalClosedGeodesic M) (a : ℝ) (ha : 0 < a) :
    range q.curve ⊆ q.tubularNeighborhood a := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  rw [q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov,
    q.tubularNeighborhood_eq_axisTube_image_of_covers hp A hAΓ hA ht hcov a ha]
  apply image_mono
  intro u hu
  change Metric.infDist u _ < a
  rw [Metric.infDist_zero_of_mem hu]
  exact ha

/-- The actual canonical-width tube of an original frontier cuff meets no
other ambient frontier component. No finiteness or intrinsic census is assumed. -/
theorem IsHyperbolicPairOfPants.frontier_inter_cuff_tube
    {P : Set X} (hP : IsHyperbolicPairOfPants M P)
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {x : X} (_hx : x ∈ frontier P)
    (htrace : range q.curve = connectedComponentIn (frontier P) x) :
    frontier P ∩ q.tubularNeighborhood (collarHalfWidth q.length.toReal) = range q.curve := by
  apply subset_antisymm
  · rintro y ⟨hy, hytube⟩
    obtain ⟨r, hr, hrtrace⟩ := hP.2.2.2 y hy
    by_contra hyq
    have hdis : Disjoint (range q.curve) (range r.curve) := by
      apply Set.disjoint_left.mpr
      intro w hwq hwr
      have he : connectedComponentIn (frontier P) x = connectedComponentIn (frontier P) y :=
        (connectedComponentIn_eq (htrace ▸ hwq)).trans
          (connectedComponentIn_eq (hrtrace ▸ hwr)).symm
      apply hyq
      rw [htrace, he]
      exact mem_connectedComponentIn hy
    have hyR : y ∈ r.tubularNeighborhood (collarHalfWidth r.length.toReal) :=
      r.trace_subset_tubularNeighborhood _ (collarHalfWidth_pos r.length_toReal_pos)
        (hrtrace.symm ▸ mem_connectedComponentIn hy)
    exact Set.disjoint_left.mp
      (q.disjoint_tubularNeighborhood_collarHalfWidth r hq hr hdis) hytube hyR
  · intro y hy
    exact ⟨connectedComponentIn_subset (frontier P) x (htrace ▸ hy),
      q.trace_subset_tubularNeighborhood _ (collarHalfWidth_pos q.length_toReal_pos) hy⟩

/-- The actual ambient frontier has finitely many connected components.
This does not assert that the ambient frontier has three distinct circles. -/
theorem IsHyperbolicPairOfPants.frontier_components_finite
    {P : Set X} (hP : IsHyperbolicPairOfPants M P) :
    {C : Set X | ∃ x ∈ frontier P, connectedComponentIn (frontier P) x = C}.Finite := by
  classical
  choose q hq htrace using fun x : frontier P => hP.2.2.2 x.val x.property
  let O (x : frontier P) := (q x).tubularNeighborhood (collarHalfWidth (q x).length.toReal)
  have hopen (x : frontier P) : IsOpen (O x) :=
    (q x).isOpen_tubularNeighborhood _ (collarHalfWidth_pos (q x).length_toReal_pos)
  have hcover : frontier P ⊆ ⋃ x : frontier P, O x := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, ?_⟩
    exact (q ⟨x, hx⟩).trace_subset_tubularNeighborhood _
      (collarHalfWidth_pos (q ⟨x, hx⟩).length_toReal_pos)
      ((htrace ⟨x, hx⟩).symm ▸ mem_connectedComponentIn hx)
  have hcompact : IsCompact (frontier P) := hP.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover O hopen hcover
  apply (t.finite_toSet.image (fun x : frontier P => connectedComponentIn (frontier P) x.val)).subset
  rintro C ⟨x, hx, rfl⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
  refine ⟨y, hyt, ?_⟩
  apply connectedComponentIn_eq
  rw [← htrace y]
  rw [← hP.frontier_inter_cuff_tube (q y) (hq y) y.property (htrace y)]
  exact ⟨hx, hxy⟩

end LowDimensionalTopology.Geometry.Surfaces
