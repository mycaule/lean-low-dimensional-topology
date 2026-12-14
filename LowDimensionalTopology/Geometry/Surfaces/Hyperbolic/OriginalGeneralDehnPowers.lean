module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeneralDehnLengthControl
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ActualMultipleCrossingTwistLength

/-! Actual annular twist powers have uniform linear length growth at every
positive geometric intersection, regardless of its multiplicity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Teichmuller.AngularTwist

set_option backward.isDefEq.respectTransparency false in
/-- Every positive geometric intersection gives uniform linear growth in
each actual original annular twist direction. -/
theorem OriginalClosedGeodesic.weakened_mul_length_le_each_dehn_pow_of_intersection_pos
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
    ((k : ℝ) / 2 - 1) * q.length.toReal ≤ r.length.toReal + mappedLoopFreeLength M r.toLoop T ∧
      ((k : ℝ) / 2 - 1) * q.length.toReal ≤ r.length.toReal + mappedLoopFreeLength M r.toLoop T.symm := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  by_cases hi1 : geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 1
  · have h := q.mul_length_le_each_dehn_pow_of_small_intersection R hg hR hGeom r hq hr
      c d hc hd (Or.inl hi1) B he ho a ha hcore hk
    dsimp only at h ⊢
    constructor <;> nlinarith [h.1, h.2, q.length_toReal_pos,
      mul_nonneg (Nat.cast_nonneg k) q.length_toReal_pos.le]
  have hi2 : 2 ≤ geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass := by omega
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
  apply q.weakened_mul_length_le_each_dehn_pow_of_crossing_control R r hq hp A Q s hs hAΓ hcov hQA
    data _ B he ho a ha hcore hk
  intro t _ht F hF E hE htE
  have hfib := originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA
  have htrace := originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA
  have hK := originalCuff_projected_slopeBand_isCompact q hq hp A Q s hs hAΓ hcov hQA
  have hoQ := hK.isClosed.isOpen_compl.preimage hpQ.1.continuous
  obtain ⟨hD, htD, hDlen⟩ := data.source_hyperbolic_and_length R hpQ
  have h := data.actual_multiple_crossing_abs_length_lower hi2 hpQ s hs hfib hoQ htrace t F hF E hE hD htD htE
  rwa [hDlen] at h

end LowDimensionalTopology.Geometry.Surfaces
