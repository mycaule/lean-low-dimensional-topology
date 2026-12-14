module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSmallIntersectionDehnLength

/-! Linear full-period length growth of integer powers of an actual annular
twist, for a simple curve with one or two intersections with its core. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Teichmuller.AngularTwist

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Every positive natural full twist gives a genuine linear lower bound,
with the same two fixed twist signs and the original full BV lengths. -/
theorem OriginalClosedGeodesic.mul_length_le_add_max_dehn_pow_of_small_intersection
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (c d : EssentialSimpleCircle X) (hc : range c.val = range q.curve)
    (hd : range d.val = range r.curve)
    (hi : geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 1 ∨
      geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 2)
    (B : Circle × I → X) (he : Topology.IsClosedEmbedding B)
    (ho : IsOpen (B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => B (z, a)) = range q.curve)
    {k : ℕ} (hk : 0 < k) :
    let C := (dehnAmbientHomeomorph B he ho) ^ k
    (k : ℝ) * q.length.toReal ≤ r.length.toReal + max
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C r.toLoop.1, r.toLoop.2.map C.continuous⟩).toReal
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C.symm r.toLoop.1, r.toLoop.2.map C.symm.continuous⟩).toReal := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  have hpos : 0 < geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass := by
    rcases hi with h | h <;> omega
  have hne : range q.curve ≠ range r.curve := by
    intro h
    have hclass := c.freeClass_eq_of_range_eq d (hc.trans (h.trans hd.symm))
    rw [hclass, geometricIntersectionNumber_self] at hpos
    exact (Nat.not_lt_zero _ hpos)
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  obtain ⟨n, hn, ⟨D⟩⟩ := exists_original_ordered_geodesic_crossings R hg hR hGeom M hp Q
    q r hq hr hne c d hc hd (q.trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA)
  subst n
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  have hfib := originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA
  have htrace := originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA
  have hK := originalCuff_projected_slopeBand_isCompact q hq hp A Q s hs hAΓ hcov hQA
  have htime : 0 < (k : ℝ) * (2 * s) := mul_pos (Nat.cast_pos.mpr hk) (by positivity)
  rcases hi with hi | hi
  · rw [hi] at D
    let D₁ := D.toOnCut (by norm_num) (LiZhongQC.s30a_p_smul hpQ D.deck_mem)
    apply q.length_le_add_max_dehn_pow_of_full_turn_control R (Nat.lt_of_succ_le hg) hR r hq hp
      A Q s hs hAΓ hcov hQA D₁ k _ B he ho a ha hcore
    intro F hF E hequiv hD htD htE
    have h := D₁.actual_single_crossing_length_lower hpQ s hs hfib
      (hK.isClosed.isOpen_compl.preimage hpQ.1.continuous) htrace
      ((k : ℝ) * (2 * s)) F hF E hequiv hD htD htE
    simpa only [abs_of_pos htime] using h
  · rw [hi] at D
    let D₂ := D.toOnCut (by norm_num) (LiZhongQC.s30a_p_smul hpQ D.deck_mem)
    apply q.length_le_add_max_dehn_pow_of_full_turn_control R (Nat.lt_of_succ_le hg) hR r hq hp
      A Q s hs hAΓ hcov hQA D₂ k _ B he ho a ha hcore
    intro F hF E hequiv hD htD htE
    have h := D₂.actual_two_crossing_length_lower hpQ s hs hfib
      (hK.isClosed.isOpen_compl.preimage hpQ.1.continuous) htrace
      ((k : ℝ) * (2 * s)) htime F hF E hequiv hD htD htE
    linarith

end LowDimensionalTopology.Geometry.Surfaces
