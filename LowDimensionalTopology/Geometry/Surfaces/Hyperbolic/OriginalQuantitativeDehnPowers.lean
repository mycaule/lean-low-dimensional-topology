module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalQuantitativeDehnLengthControl
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AngularQuantitativeLength

/-! Every original positive-intersection twist power has a quantitative
length error with the actual geometric intersection multiplicity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Teichmuller.AngularTwist

set_option backward.isDefEq.respectTransparency false in
/-- The original integer annular twist has the actual intersection slope,
with a uniform error in both fixed twist directions. -/
theorem OriginalClosedGeodesic.dehn_pow_length_error_of_intersection_pos
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (c d : EssentialSimpleCircle X) (hc : range c.val = range q.curve)
    (hd : range d.val = range r.curve)
    (hi : 0 < geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass)
    (B : Circle × I → X) (he : Topology.IsClosedEmbedding B)
    (ho : IsOpen (B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => B (z, a)) = range q.curve) {k : ℕ} (hk : 0 < k) :
    let T := (dehnAmbientHomeomorph B he ho) ^ k
    |mappedLoopFreeLength M r.toLoop T - (k : ℝ) * (geometricIntersectionNumber R hg hR hGeom c.freeClass
      d.freeClass : ℝ) * q.length.toReal| ≤
        r.length.toReal + (geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass : ℝ) * (2 *
      q.length.toReal + 4) ∧
      |mappedLoopFreeLength M r.toLoop T.symm - (k : ℝ) * (geometricIntersectionNumber R hg hR hGeom c.freeClass
      d.freeClass : ℝ) * q.length.toReal| ≤
        r.length.toReal + (geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass : ℝ) * (2 *
      q.length.toReal + 4) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  have hpos := hi
  have hne : range q.curve ≠ range r.curve := by
    intro h
    have hc' := c.freeClass_eq_of_range_eq d (hc.trans (h.trans hd.symm))
    rw [hc', geometricIntersectionNumber_self] at hpos
    exact Nat.not_lt_zero _ hpos
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  obtain ⟨n, hn, ⟨D⟩⟩ := exists_original_ordered_geodesic_crossings R hg hR hGeom M hp Q
    q r hq hr hne c d hc hd (q.trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA)
  subst n
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  let data := D.toOnCut hpos (LiZhongQC.s30a_p_smul hpQ D.deck_mem)
  apply q.dehn_pow_length_error_of_crossing_control R r hq hp A Q s hs hAΓ hcov hQA
    data _ B he ho a ha hcore hk
  intro t _ht F hF E hE htE
  have hfib := originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA
  have htrace := originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA
  have hK := originalCuff_projected_slopeBand_isCompact q hq hp A Q s hs hAΓ hcov hQA
  have hoQ := hK.isClosed.isOpen_compl.preimage hpQ.1.continuous
  obtain ⟨hD, htD, hDlen⟩ := data.source_hyperbolic_and_length R hpQ
  have h := data.actual_crossing_length_error hpos hpQ s hs hfib hoQ htrace t F hF E hE hD htD htE
  rwa [hDlen] at h

end LowDimensionalTopology.Geometry.Surfaces
