module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenBoundaryGeodesics
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNoncompactUniqueness
public import LowDimensionalTopology.Geometry.Surfaces.GeneralMulticurve

/-!
# A genuine original finite geodesic boundary multicurve

Each retained essential circle has its actual original closed-geodesic trace.
Distinct unoriented free classes are proved using the noncompact trace
uniqueness theorem, including the actual reversed family with unchanged
ranges. The resulting finite nonempty multicurve has exactly the original
retained-boundary image, without a multicurve or geodesic certificate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Teichmuller
open LowDimensionalTopology.Unproved.Teichmuller

/-- Reversing the actual circle retains exactly its original geometric range. -/
theorem EssentialSimpleCircle.range_reverse
    {X : Type} [TopologicalSpace X] (c : EssentialSimpleCircle X) :
    range c.reverse.val = range c.val := by
  ext x
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z⁻¹, hz⟩
  · rintro ⟨z, hz⟩
    refine ⟨z⁻¹, ?_⟩
    change c.val ((z⁻¹)⁻¹) = x
    rw [inv_inv]
    exact hz

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- The original retained census is a genuine geodesic multicurve. Distinct
unoriented classes follow from actual closed-geodesic trace uniqueness, not
from disjointness alone. -/
theorem OriginalGeodesicBoundaryInput.stabilizerBoundaryFamily_isGeodesicMulticurve
    {n : ℕ} (c : Fin n → EssentialSimpleCircle input.stabilizerSurface)
    (hdis : Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val)))
    (hfront : input.stabilizerModel.discCover '' frontier input.stabilizerRegion = ⋃ i, range (c i).val) :
    IsGeodesicMulticurve input.stabilizerModel (range c) := by
  let cR : Fin n → EssentialSimpleCircle input.stabilizerSurface := fun i => (c i).reverse
  have hdisR : Pairwise (fun i j => Disjoint (range (cR i).val) (range (cR j).val)) := by
    intro i j hij
    simpa only [cR, EssentialSimpleCircle.range_reverse] using hdis hij
  have hfrontR : input.stabilizerModel.discCover '' frontier input.stabilizerRegion =
      ⋃ i, range (cR i).val :=
    hfront.trans (iUnion_congr fun i => (EssentialSimpleCircle.range_reverse (c i)).symm)
  constructor
  · constructor
    · intro a ha b hb hab
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      exact hdis (fun he => hab (congrArg c he))
    · intro a ha b hb hclass
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      by_contra hne
      have hij : i ≠ j := fun he => hne (congrArg c he)
      obtain ⟨q, hqtrace, hqfree⟩ := input.stabilizerBoundaryCircle_exists_closed_geodesic c hdis hfront i
      have htrace : range (c i).val = range (c j).val := by
        rcases (EssentialSimpleCircle.freeClass_eq_iff (c i) (c j)).mp hclass with hhom | hhom
        · obtain ⟨r, hrtrace, hrfree⟩ := input.stabilizerBoundaryCircle_exists_closed_geodesic c hdis hfront j
          have hfree := LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_symm hqfree)
            (LiZhongQC.s30b_fh_trans (circleRepresentativeLoop_homotopic hhom) hrfree)
          exact hqtrace.symm.trans ((q.trace_eq_of_freelyHomotopic_general r hfree).trans hrtrace)
        · obtain ⟨r, hrtrace, hrfree⟩ := input.stabilizerBoundaryCircle_exists_closed_geodesic cR hdisR hfrontR j
          have hfree := LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_symm hqfree)
            (LiZhongQC.s30b_fh_trans (circleRepresentativeLoop_homotopic hhom) hrfree)
          exact hqtrace.symm.trans ((q.trace_eq_of_freelyHomotopic_general r hfree).trans
            (hrtrace.trans (EssentialSimpleCircle.range_reverse (c j))))
      have hci : (c i).val 1 ∈ range (c i).val := mem_range_self 1
      have hcj : (c i).val 1 ∈ range (c j).val := htrace ▸ hci
      exact disjoint_left.mp (hdis hij) hci hcj
  · rintro a ⟨i, rfl⟩
    obtain ⟨q, htrace, _hfree⟩ := input.stabilizerBoundaryCircle_exists_closed_geodesic c hdis hfront i
    exact ⟨q, htrace⟩

/-- A genuinely finite nonempty geodesic multicurve with exactly the same
original retained-boundary image has now been produced. -/
theorem OriginalBorderedHyperbolicInput.exists_stabilizerGeodesicBoundary
    (input : OriginalBorderedHyperbolicInput U A) :
    ∃ C : Set (EssentialSimpleCircle input.stabilizerSurface),
      C.Finite ∧ C.Nonempty ∧ IsGeodesicMulticurve input.stabilizerModel C ∧
      hubbardCurveUnion C = input.stabilizerInclusion '' (U : Set S)ᶜ := by
  obtain ⟨n, hn, c, hdis, hfront⟩ := input.exists_stabilizerBoundary_essential_circles
  have hUnion : hubbardCurveUnion (range c) = ⋃ i, range (c i).val := by
    unfold hubbardCurveUnion
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨a, ⟨i, rfl⟩, hy⟩
      exact ⟨i, hy⟩
    · rintro ⟨i, hy⟩
      exact ⟨c i, ⟨i, rfl⟩, hy⟩
  refine ⟨range c, finite_range c, ⟨c ⟨0, hn⟩, mem_range_self _⟩,
    input.stabilizerBoundaryFamily_isGeodesicMulticurve c hdis hfront, ?_⟩
  exact hUnion.trans (hfront.symm.trans input.stabilizerRegion_frontier_image)

end LowDimensionalTopology.Geometry.Surfaces
