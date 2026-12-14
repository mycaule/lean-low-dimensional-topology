module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSingleCrossingDehnLength

/-! The one-intersection Dehn length estimate on arbitrary original simple
closed geodesics and an arbitrary actual annulus around the first trace. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Teichmuller.AngularTwist

set_option backward.isDefEq.respectTransparency false in
/-- If two original simple classes intersect once, either annular twist sign
satisfies a uniform maximum length estimate on the unchanged original surface.
No normalized collar, covering matrix or finite crossing data is an input. -/
theorem OriginalClosedGeodesic.length_le_add_max_dehn_of_intersection_one
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (c d : EssentialSimpleCircle X) (hc : range c.val = range q.curve)
    (hd : range d.val = range r.curve)
    (hi : geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 1)
    (B : Circle × I → X) (he : IsClosedEmbedding B)
    (ho : IsOpen (B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => B (z, a)) = range q.curve) :
    let C := dehnAmbientHomeomorph B he ho
    q.length.toReal ≤ r.length.toReal + max
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C r.toLoop.1, r.toLoop.2.map C.continuous⟩).toReal
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C.symm r.toLoop.1, r.toLoop.2.map C.symm.continuous⟩).toReal := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  have hne : range q.curve ≠ range r.curve := by
    intro h
    have hclass := c.freeClass_eq_of_range_eq d (hc.trans (h.trans hd.symm))
    rw [hclass, geometricIntersectionNumber_self] at hi
    contradiction
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  obtain ⟨n, hn, ⟨D⟩⟩ := exists_original_ordered_geodesic_crossings R hg hR hGeom M hp Q
    q r hq hr hne c d hc hd (q.trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA)
  have hn1 : n = 1 := hn.trans hi
  subst n
  rw [hi] at D
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  exact q.length_le_add_max_dehn_of_single_crossing_period R (Nat.lt_of_succ_le hg) hR r hq
    hp A Q s hs hAΓ hcov hQA
    (D.toOnCut (by norm_num) (LiZhongQC.s30a_p_smul hpQ D.deck_mem)) B he ho a ha hcore

end LowDimensionalTopology.Geometry.Surfaces
