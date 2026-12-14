/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPeriodicStripClocks
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPeriodicClockMinimum

/-! A transverse period of an actual simple cuff has a strictly convex
proper displacement minimum along any genuine raw angular family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)


set_option backward.isDefEq.respectTransparency false in
/-- The cut set comprises every intersection in a complete period; there
is no restriction to a particular finite number of crossings. -/
theorem originalCuff_periodic_displacement_minimum
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q τ : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hne : range τ.curve ≠ range q.curve) (Q : Deck)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ (LiZhongQC.adjustProjection M.halfPlaneCover Q))
    (s : ℝ) (hs : 0 < s)
    (htrace : range q.curve = LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      (HalfPlaneLine.vertical 0).carrier)
    (ho : let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
      IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hf : let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
      ∀ z ∈ hCanonicalRegion (hLogDilationSL s), ∀ w ∈ hCanonicalRegion (hLogDilationSL s),
        p z = p w ↔ ∃ n : ℤ, w = hLogDilationSL (n * s) • z)
    (D B : Deck) (hD : D ∈ Γ) (hB : B ∈ Γ) (γ : ℝ → ℍ) (hγ : IsHGeodesicParam γ)
    (d : ℝ) (hd : 0 < d) (hperiod : ∀ r, γ (r + d) = D • γ r)
    (hτ : LiZhongQC.adjustProjection M.halfPlaneCover Q '' range γ = range τ.curve)
    (hbase : γ 0 ∈ range (stripClock B))
    (F : ℝ → ℍ ≃ₜ ℍ)
    (hF : ∀ t, IsAngularPlaneLift (LiZhongQC.adjustProjection M.halfPlaneCover Q) s hs t (F t))
    (f : ℝ → ℝ) (hc : Continuous f)
    (hlower : ∀ t u, f t ≤ dist (F t (stripClock B u)) (F t (D • stripClock B u)))
    (hmin : ∀ t, ∃ u, f t = dist (F t (stripClock B u)) (F t (D • stripClock B u))) :
    StrictConvexOn ℝ univ f ∧ IsProperMap f ∧ ∃! s : ℝ, ∀ r : ℝ, f s ≤ f r := by
  let := R.toRiemannAtlas.toChartedSpace
  let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let E := {r : ℝ | r ∈ Icc 0 d ∧ p (γ r) ∈ range q.curve}
  have hE : E.Finite := q.finite_lift_intersection_parameters τ hne p hp.1.isLocalHomeomorph
    γ hγ hτ.symm 0 d
  obtain ⟨A, h₀, hd', hA, ha, hv⟩ := choose_periodic_strip_clocks hp D B hD hB γ d hd hperiod hbase
  let α := fun r => stripClock (A r)
  let speed := fun r => crossingSpeed γ (A r) r
  have hα (r : ℝ) : IsHGeodesicParam (α r) := stripClock_isHGeodesicParam (A r)
  have hcov (r : ℝ) (w : ℍ) : p (A r • w) = p w := LiZhongQC.s30a_p_smul hp (hA r) w
  have him (r : ℝ) : p '' range (α r) = range q.curve :=
    (stripClock_projected_trace (A r) (hcov r)).trans htrace.symm
  have htrans (r : ℝ) : range γ ≠ range (α r) :=
    fun he => hne (hτ.symm.trans ((congrArg (p '' ·) he).trans (him r)))
  have hcross (r : ℝ) (hr : r ∈ E) : γ r ∈ range (α r) :=
    ha r (htrace ▸ hr.2)
  have hne' (x : ℝ) (hx : x ∈ E) (y : ℝ) (hy : y ∈ E) (hxy : x ≠ y) :
      range (α x) ≠ range (α y) :=
    transverse_stripClocks_ne hγ (A x) (A y) (htrans x) (hcross _ hx) (hcross _ hy) hxy
  have hdis : E.Pairwise fun x y => Disjoint (range (α x)) (range (α y)) := by
    intro x hx y hy hxy
    obtain ⟨L, K, hL, hK, hLK⟩ := q.exists_adjusted_translated_axis_lines_hDisjoint hq
      Q hp htrace (A x) (A y) (hA x) (hA y) (hne' x hx y hy hxy)
    change range (α x) = L.carrier at hL
    change range (α y) = K.carrier at hK
    rw [hL, hK]
    exact hLK.2.2
  have hdeck (u v : ℍ) (huv : p u = p v) :
      ∃ C : Deck, (∀ w : ℍ, p (C • w) = p w) ∧ C • u = v := by
    obtain ⟨C, hC, he⟩ := (hp.2.2.2 u v).mp huv
    exact ⟨C, LiZhongQC.s30a_p_smul hp hC, he⟩
  have hadj (x : ℝ) (hx : x ∈ E) (y : ℝ) (hy : y ∈ E) (hxy : x < y)
      (hem : E ∩ Ioo x y = ∅) (t u v : ℝ) :
      twistCrossingSegmentDistance F α x y t u v =
        dist (α x (u - speed x * t)) (α y (v + speed y * t)) := by
    refine (hF t).adjacent_distance p s hp.1.isLocalHomeomorph hf hs t (F t)
      ho hdeck hγ hxy (A x) (A y) (hcov x) (hcov y) (hcross _ hx) (hcross _ hy)
      (htrans x) (htrans y) ?_ u v
    intro r hr h
    have hmem : r ∈ E := ⟨⟨hx.1.1.trans hr.1.le, hr.2.le.trans hy.1.2⟩, htrace.symm ▸ h⟩
    exact notMem_empty r (hem ▸ (show r ∈ E ∩ Ioo x y from ⟨hmem, hr⟩))
  have hmid : TwistAdjacentSegmentMidpointControl E F α speed :=
    fun x hx y hy hxy hem => midpoint_control_of_shifted_distance F α speed x y
      (hα x) (hα y) (hdis hx hy hxy.ne) (hadj x hx y hy hxy hem)
  have hbounds : TwistAdjacentSegmentEndpointBounds E F α speed := by
    intro x hx y hy hxy hem M
    obtain ⟨C, hC⟩ := q.adjusted_translated_axis_sublevel_parameters_bounded hq
      Q hp htrace (A x) (A y) (hA x) (hA y) (hne' x hx y hy hxy.ne) M
    refine ⟨C, fun t u v hu => ?_⟩
    rw [hadj x hx y hy hxy hem] at hu
    exact hC _ _ hu
  have hstart : p (γ 0) ∈ range q.curve :=
    stripClock_projected_trace B (LiZhongQC.s30a_p_smul hp hB) |>.trans htrace.symm ▸
      mem_image_of_mem p hbase
  have h0E : 0 ∈ E := ⟨left_mem_Icc.mpr hd.le, hstart⟩
  have hdE : d ∈ E := by
    refine ⟨right_mem_Icc.mpr hd.le, ?_⟩
    rw [← zero_add d, hperiod]
    rwa [show p (D • γ 0) = p (γ 0) from LiZhongQC.s30a_p_smul hp hD _]
  have he (t u : ℝ) : twistCrossingSegmentDistance F α 0 d t u u =
      dist (F t (stripClock B u)) (F t (D • stripClock B u)) := by
    simp only [twistCrossingSegmentDistance, α, h₀, hd', stripClock, mul_smul]
  refine strictConvex_proper_of_periodic_clocks F α speed 0 d
    (twistCrossingSegmentMidpointControl_of_adjacent E hE hγ α (fun r _ => hα r) hdis hcross
      F speed hmid 0 h0E d hdE hd)
    (twistCrossingSegmentEndpointBounds_of_adjacent E hE hγ α (fun r _ => hα r) hdis hcross
      F speed hbounds 0 h0E d hdE hd)
    hv (stripSpeed_ne_zero _) f hc (fun t u => (hlower t u).trans_eq (he t u).symm) ?_
  intro t
  obtain ⟨u, hu⟩ := hmin t
  exact ⟨u, hu.trans (he t u).symm⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
