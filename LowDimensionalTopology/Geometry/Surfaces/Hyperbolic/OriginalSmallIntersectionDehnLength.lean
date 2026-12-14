module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalOneIntersectionDehnLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ActualTwoCrossingTwistLength

/-! Original full-turn length control for one or two actual intersections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The actual two-crossing angular estimate returns to either fixed
annular twist class on the unchanged original surface. -/
theorem OriginalClosedGeodesic.length_le_add_max_dehn_of_double_crossing_period
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (D : NativeOnCutCrossingPeriodData (LiZhongQC.adjustProjection M.halfPlaneCover Q)
      (LiZhongQC.conjGroup Γ Q) (range q.curve) r.toLoop r.length.toReal 2)
    (B : Circle × I → X) (he : Topology.IsClosedEmbedding B)
    (ho : IsOpen (B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => B (z, a)) = range q.curve) :
    let C := dehnAmbientHomeomorph B he ho
    q.length.toReal ≤ r.length.toReal + max
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C r.toLoop.1, r.toLoop.2.map C.continuous⟩).toReal
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C.symm r.toLoop.1, r.toLoop.2.map C.symm.continuous⟩).toReal := by
  apply q.length_le_add_max_dehn_of_full_turn_control R hg hR r hq hp A Q s hs hAΓ hcov hQA
    D _ B he ho a ha hcore
  intro F hF E hequiv hD htD htE
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  have hK := originalCuff_projected_slopeBand_isCompact q hq hp A Q s hs hAΓ hcov hQA
  have h := D.actual_two_crossing_length_lower hpQ s hs
    (originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA)
    (hK.isClosed.isOpen_compl.preimage hpQ.1.continuous)
    (originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA)
    (2 * s) (by positivity) F hF E hequiv hD htD htE
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- One or two geometric intersections suffice for the uniform original
maximum estimate, including a separating core. -/
theorem OriginalClosedGeodesic.length_le_add_max_dehn_of_small_intersection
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
    (hcore : range (fun z => B (z, a)) = range q.curve) :
    let C := dehnAmbientHomeomorph B he ho
    q.length.toReal ≤ r.length.toReal + max
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C r.toLoop.1, r.toLoop.2.map C.continuous⟩).toReal
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C.symm r.toLoop.1, r.toLoop.2.map C.symm.continuous⟩).toReal := by
  rcases hi with hi | hi
  · exact q.length_le_add_max_dehn_of_intersection_one R hg hR hGeom r hq hr c d hc hd hi
      B he ho a ha hcore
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
  subst n
  rw [hi] at D
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  exact q.length_le_add_max_dehn_of_double_crossing_period R (Nat.lt_of_succ_le hg) hR r hq
    hp A Q s hs hAΓ hcov hQA
    (D.toOnCut (by norm_num) (LiZhongQC.s30a_p_smul hpQ D.deck_mem)) B he ho a ha hcore

end LowDimensionalTopology.Geometry.Surfaces
