/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.

Uses the actual Baer isotopies of The PaperLib contributors, imported through
the project's original-circle bridge. Source: google-deepmind/formal-papers,
PaperLib/Topology/SurfaceMappingClass/TwistGenerationProof/MultiCurveStraightening.lean.
The crossing-count argument is the full-lift argument of Farb--Margalit,
A Primer on Mapping Class Groups, Section 1.2.4.
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.SimpleCircleLiftIntersectionCount
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicCircleParameter
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.EquivariantAxisIntersection
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerMulticurveStraightening
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.Covering.HomotopicIdentityLift
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.Covering.PathLifting
public import LowDimensionalTopology.Geometry.Hyperbolic.Covering.UniformCharts
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.DisjointHyperbolicDirections

/-! Actual all-representative intersection lower bounds for original geodesics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Geometry.Teichmuller

private theorem circle_range_equivariant_lift
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (c d : EssentialSimpleCircle X) (hcd : c.freeClass = d.freeClass) :
    ∃ (h : X ≃ₜ X) (H : ℍ ≃ₜ ℍ),
      h '' range c.val = range d.val ∧
      (∀ z, M.halfPlaneCover (H z) = h (M.halfPlaneCover z)) ∧
      ∀ (D : deck M.halfPlaneCover) z, H (D • z) = D • H z := by
  let := R.t2Space
  let e := originalHomeomorphPaperLibGeodesicSurface R hg hR
  have hpair : Pairwise (fun i j : Fin 1 => Disjoint
      (range ((fun _ : Fin 1 => c) i).val) (range ((fun _ : Fin 1 => c) j).val)) := by
    intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  have hpair' : Pairwise (fun i j : Fin 1 => Disjoint
      (range ((fun _ : Fin 1 => d) i).val) (range ((fun _ : Fin 1 => d) j).val)) := by
    intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  obtain ⟨Phi, hPhi⟩ := PaperLibBaer.exists_ambientIsotopy_matching_finite_family
    hg e 1 (fun _ => c) (fun _ => d) hpair hpair'
    (fun i j _ => Subsingleton.elim i j) (fun _ => hcd)
  let h := Phi.finalHomeomorph
  have hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id X) :=
    (Homeomorph.homotopic_id_of_mem_isotopyIdentitySubgroup
      (Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Phi, rfl⟩)).symm
  let : SimplyConnectedSpace ℍ := hyperbolicPlane_simplyConnectedSpace
  let : LocallyPathConnectedSpace ℍ := (RiemannAtlas.ofManifold ℍ).locallyPathConnectedSpace
  have hfiber (u v : ℍ) : M.halfPlaneCover u = M.halfPlaneCover v ↔
      ∃ D : deck M.halfPlaneCover, D • u = v := by
    constructor
    · exact covering_exists_deck_map M.halfPlaneCover_covering u v
    · rintro ⟨D, rfl⟩
      exact (deck.proj_smul D u).symm
  obtain ⟨H, hH, hcomm⟩ :=
    Auxiliary.Topology.exists_equivariant_homeomorph_lift_of_homotopic_id
      M.halfPlaneCover M.halfPlaneCover_covering M.halfPlaneCover_surjective
      (fun D z => deck.proj_smul D z) hfiber h hhom
  exact ⟨h, H, hPhi 0, hH, hcomm⟩

private theorem deck_is_source_matrix
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) [ChartedSpace ℂ X]
    {Gamma : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : LiZhongQC.IsUniformization Gamma M.halfPlaneCover)
    (D : deck M.halfPlaneCover) :
    ∃ C : Matrix.SpecialLinearGroup (Fin 2) ℝ, C ∈ Gamma ∧
      ∀ z : ℍ, D • z = C • z := by
  obtain ⟨C, hC, hCI⟩ := (hp.2.2.2 UpperHalfPlane.I (D • UpperHalfPlane.I)).mp
    (deck.proj_smul D UpperHalfPlane.I).symm
  have heq : (fun z : ℍ => D • z) = (fun z : ℍ => C • z) := by
    apply hp.1.eq_of_comp_eq D.val.continuous (Homeomorph.smul C).continuous ?_
      UpperHalfPlane.I hCI.symm
    funext z
    exact (deck.proj_smul D z).trans (LiZhongQC.s30a_p_smul hp hC z).symm
  exact ⟨C, hC, fun z => congrFun heq z⟩

/-- Every pair of actual embedded circles in the original geodesic classes
has at least as many actual points of intersection as the two geodesics. -/
theorem OriginalClosedGeodesic.intersection_encard_le_of_simple_circles
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q r : OriginalClosedGeodesic M)
    (hneq : range q.curve ≠ range r.curve)
    (c0 d0 : EssentialSimpleCircle X)
    (hc0 : ∀ t : ℝ, c0.val (Circle.exp (2 * Real.pi * t)) = q.curve t)
    (hd0 : ∀ t : ℝ, d0.val (Circle.exp (2 * Real.pi * t)) = r.curve t)
    (c d : EssentialSimpleCircle X)
    (hc : c0.freeClass = c.freeClass) (hd : d0.freeClass = d.freeClass) :
    (range q.curve ∩ range r.curve).encard ≤ (range c.val ∩ range d.val).encard := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Gamma, _hGamma, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, htA, hAG, _hcovA, f, hfp, hfper, hfrange⟩ :=
    q.exists_actual_hyperbolic_axis_lift hp
  obtain ⟨B, hB, htB, hBG, _hcovB, k, hkp, hkper, hkrange⟩ :=
    r.exists_actual_hyperbolic_axis_lift hp
  obtain ⟨u, H, hu, hH, hHcomm⟩ := circle_range_equivariant_lift R hg hR M c0 c hc
  obtain ⟨v, K, hv, hK, hKcomm⟩ := circle_range_equivariant_lift R hg hR M d0 d hd
  let p := M.halfPlaneCover
  let G := deck p
  let sourceDeck (C : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hC : C ∈ Gamma) : G :=
    ⟨(hSLIsometry C).toHomeomorph, funext (LiZhongQC.s30a_p_smul hp hC)⟩
  let a : G := sourceDeck A hAG
  let b : G := sourceDeck B hBG
  let L := hHyperbolicAxis A hA htA
  let N := hHyperbolicAxis B hB htB
  have hprojL : p '' L.carrier = range q.curve := by
    rw [← hfrange, ← range_comp]
    exact congrArg range (funext hfp)
  have hprojN : p '' N.carrier = range r.curve := by
    rw [← hkrange, ← range_comp]
    exact congrArg range (funext hkp)
  have hL (n : ℤ) (z : ℍ) (hz : z ∈ L.carrier) : a ^ n • z ∈ L.carrier := by
    obtain ⟨t, rfl⟩ := hfrange.symm ▸ hz
    rw [circleLift_integer_equivariance a f hfper]
    exact hfrange ▸ mem_range_self _
  have hN (n : ℤ) (z : ℍ) (hz : z ∈ N.carrier) : b ^ n • z ∈ N.carrier := by
    obtain ⟨t, rfl⟩ := hkrange.symm ▸ hz
    rw [circleLift_integer_equivariance b k hkper]
    exact hkrange ▸ mem_range_self _
  have hneLine (D : G) : N.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ
      (deck_is_source_matrix M hp D).choose) ≠ L := by
    intro he
    apply hneq
    rw [← hprojL, ← hprojN, ← he, HalfPlaneLine.realGLMap_carrier, ← image_comp]
    have hC := (deck_is_source_matrix M hp D).choose_spec.1
    exact congrArg (fun F : ℍ → X => F '' N.carrier)
      (funext (LiZhongQC.s30a_p_smul hp hC))
  have hunique (D : G) : (L.carrier ∩ (D • ·) '' N.carrier).Subsingleton := by
    let C := (deck_is_source_matrix M hp D).choose
    have hD := (deck_is_source_matrix M hp D).choose_spec.2
    have hmap : (N.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ C)).carrier =
        (D • ·) '' N.carrier := by
      rw [HalfPlaneLine.realGLMap_carrier]
      exact congrArg (fun F : ℍ → ℍ => F '' N.carrier) (funext hD).symm
    rw [← hmap]
    exact HalfPlaneLine.inter_subsingleton (hneLine D).symm
  have hforce (D : G) (hcross : (L.carrier ∩ (D • ·) '' N.carrier).Nonempty) :
      ∃ s t : ℝ, H (f s) = D • K (k t) := by
    obtain ⟨C, hCG, hD⟩ := deck_is_source_matrix M hp D
    let E := C * B * C⁻¹
    have hEG : E ∈ Gamma := Gamma.mul_mem (Gamma.mul_mem hCG hBG) (Gamma.inv_mem hCG)
    have hE : realSLMobius E ≠ 1 := hSL_nontrivial_conjugation B C hB
    have htE : 4 < (Matrix.trace E.val) ^ 2 := by
      dsimp only [E]
      rwa [hSL_trace_conjugation]
    have haxis : (hHyperbolicAxis E hE htE).carrier = (D • ·) '' N.carrier := by
      rw [hHyperbolicAxis_conjugation B C hB htB, HalfPlaneLine.realGLMap_carrier]
      exact congrArg (fun F : ℍ → ℍ => F '' N.carrier) (funext hD).symm
    have hne : L ≠ hHyperbolicAxis E hE htE := by
      intro he
      apply hneq
      rw [← hprojL, ← hprojN, he, haxis, ← image_comp]
      exact congrArg (fun F : ℍ → X => F '' N.carrier) (funext (deck.proj_smul D))
    let T := K.trans H.symm
    have hT (z : ℍ) : T (E • z) = E • T z := by
      change H.symm (K (E • z)) = E • H.symm (K z)
      apply H.injective
      have hHe (w : ℍ) : H (E • w) = E • H w := hHcomm (sourceDeck E hEG) w
      rw [H.apply_symm_apply, hHe, H.apply_symm_apply]
      exact hKcomm (sourceDeck E hEG) z
    obtain ⟨z, hzL, w, hw, hwz⟩ := axis_inter_equivariant_homeomorph_axis
      E hE htE L hne (haxis.symm ▸ hcross) T hT
    obtain ⟨s, hs⟩ := hfrange.symm ▸ hzL
    obtain ⟨w0, hw0, hDw0⟩ := haxis ▸ hw
    change D • w0 = w at hDw0
    obtain ⟨t, ht⟩ := hkrange.symm ▸ hw0
    refine ⟨s, t, ?_⟩
    have he : H z = K w := by
      rw [← hwz]
      exact H.apply_symm_apply (K w)
    rw [← hs, ← hDw0, ← ht] at he
    exact he.trans (hKcomm D (k t))
  let c' := c0.mapHomeomorph u
  let d' := d0.mapHomeomorph v
  have hc'range : range c'.val = range c.val := by
    change range (u ∘ c0.val) = _
    rw [range_comp, hu]
  have hd'range : range d'.val = range d.val := by
    change range (v ∘ d0.val) = _
    rw [range_comp, hv]
  rw [← hprojL, ← hprojN, ← hc'range, ← hd'range]
  apply projected_intersection_encard_le_of_simple_circle_lifts
    p (fun D z => deck.proj_smul D z)
    (fun z w hzw => covering_exists_deck_map M.halfPlaneCover_covering z w hzw)
    (fun D z hz => Auxiliary.Topology.covering_deck_fixedPoint_eq_one
      M.halfPlaneCover_covering D z hz)
    a b L.carrier N.carrier hL hN hunique c'.val d'.val c'.property.1 d'.property.1
    (H ∘ f) (K ∘ k)
  · intro t
    change M.halfPlaneCover (H (f t)) = u (c0.val (Circle.exp (2 * Real.pi * t)))
    rw [hH, hfp, hc0]
  · intro t
    change M.halfPlaneCover (K (k t)) = v (d0.val (Circle.exp (2 * Real.pi * t)))
    rw [hK, hkp, hd0]
  · intro t
    change H (f (t + 1)) = a • H (f t)
    rw [hfper]
    exact hHcomm a (f t)
  · intro t
    change K (k (t + 1)) = b • K (k t)
    rw [hkper]
    exact hKcomm b (k t)
  · exact hforce

end LowDimensionalTopology.Geometry.Surfaces
