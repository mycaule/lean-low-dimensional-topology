/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.SharedArcLiftIntersectionCount
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffLiftAxis
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicIntersectionLowerBound
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.ConnectedInvariantAxisCrossing

/-! Counting original geodesic intersections using a representative sharing one lifted arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

private theorem sharedArc_deck_is_matrix
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) [ChartedSpace ℂ X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (D : deck M.halfPlaneCover) :
    ∃ C : Matrix.SpecialLinearGroup (Fin 2) ℝ, C ∈ Γ ∧
      ∀ z : ℍ, D • z = C • z := by
  obtain ⟨C, hC, hCI⟩ := (hp.2.2.2 UpperHalfPlane.I (D • UpperHalfPlane.I)).mp
    (deck.proj_smul D UpperHalfPlane.I).symm
  have heq : (fun z : ℍ => D • z) = (fun z : ℍ => C • z) := by
    apply hp.1.eq_of_comp_eq D.val.continuous (Homeomorph.smul C).continuous ?_
      UpperHalfPlane.I hCI.symm
    funext z
    exact (deck.proj_smul D z).trans (LiZhongQC.s30a_p_smul hp hC z).symm
  exact ⟨C, hC, fun z => congrFun heq z⟩

/-- A full periodic lift which follows one lift of a simple geodesic, with
all its remaining projected crossings in `S`, bounds the actual geodesic
intersection count by `S.encard + 1`. -/
theorem OriginalClosedGeodesic.intersection_encard_le_shared_periodic_lift
    {X : Type} [TopologicalSpace X] [CompactSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R}
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hneq : range q.curve ≠ range r.curve)
    (c : C(Circle, X)) (hc : Function.Injective c)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hBG : B ∈ Γ)
    (hB : realSLMobius B ≠ 1) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (hcovB : LiZhongQC.Covers M.halfPlaneCover B r.toLoop)
    (H : ℝ → ℍ) (hH : Continuous H)
    (hHproj : ∀ t, M.halfPlaneCover (H t) = c (Circle.exp (2 * Real.pi * t)))
    (hHper : ∀ t, H (t + 1) = B • H t)
    (L : HalfPlaneLine) (hHL : H 0 ∈ L.carrier)
    (hLproj : M.halfPlaneCover '' L.carrier ⊆ range q.curve)
    (S : Set X)
    (hpieces : ∀ t ∈ Icc (0 : ℝ) 1, M.halfPlaneCover (H t) ∈ range q.curve →
      H t ∈ L.carrier ∨ M.halfPlaneCover (H t) ∈ S) :
    (range q.curve ∩ range r.curve).encard ≤ S.encard + 1 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let p := M.halfPlaneCover
  let G := deck p
  let sourceDeck (C : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hC : C ∈ Γ) : G :=
    ⟨(hSLIsometry C).toHomeomorph, funext (LiZhongQC.s30a_p_smul hp hC)⟩
  obtain ⟨A, hA, htA, hAG, _hcovA, f, hfp, hfper, hfrange⟩ :=
    q.exists_actual_hyperbolic_axis_lift hp
  let a : G := sourceDeck A hAG
  let b : G := sourceDeck B hBG
  let L₀ := hHyperbolicAxis A hA htA
  let N := hHyperbolicAxis B hB htB
  have hprojL : p '' L₀.carrier = range q.curve := by
    rw [← hfrange, ← range_comp]
    exact congrArg range (funext hfp)
  have hprojN : p '' N.carrier = range r.curve :=
    (r.trace_eq_axis_image_of_covers hp B hBG hB htB hcovB).symm
  obtain ⟨c₀, hc₀param, _hc₀range, _hc₀free⟩ :=
    q.exists_essentialSimpleCircle_parameter hq
  have hL₀ (n : ℤ) (z : ℍ) (hz : z ∈ L₀.carrier) : a ^ n • z ∈ L₀.carrier := by
    obtain ⟨t, rfl⟩ := hfrange.symm ▸ hz
    rw [circleLift_integer_equivariance a f hfper]
    exact hfrange ▸ mem_range_self _
  obtain ⟨κ, hκ, hκrange, hT, hκper⟩ := exists_unitSpeed_axis_with_actual_period B hB htB
  let T := hTranslationLength (hSLIsometry B)
  let k : ℝ → ℍ := fun t => κ (T * t)
  have hkper (t : ℝ) : k (t + 1) = b • k t := by
    change κ (T * (t + 1)) = B • κ (T * t)
    rw [mul_add, mul_one, hκper]
  have hkrange : range k = N.carrier := by
    rw [← hκrange]
    apply subset_antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨T * t, rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨t / T, congrArg κ (mul_div_cancel₀ t hT.ne')⟩
  have hN (n : ℤ) (z : ℍ) (hz : z ∈ N.carrier) : b ^ n • z ∈ N.carrier := by
    obtain ⟨t, rfl⟩ := hkrange.symm ▸ hz
    rw [circleLift_integer_equivariance b k hkper]
    exact hkrange ▸ mem_range_self _
  have hneLine (D : G) : N.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ
      (sharedArc_deck_is_matrix M hp D).choose) ≠ L₀ := by
    intro he
    apply hneq
    rw [← hprojL, ← hprojN, ← he, HalfPlaneLine.realGLMap_carrier, ← image_comp]
    exact congrArg (fun F : ℍ → X => F '' N.carrier)
      (funext (LiZhongQC.s30a_p_smul hp (sharedArc_deck_is_matrix M hp D).choose_spec.1))
  have hunique (D : G) : (L₀.carrier ∩ (D • ·) '' N.carrier).Subsingleton := by
    let C := (sharedArc_deck_is_matrix M hp D).choose
    have hD := (sharedArc_deck_is_matrix M hp D).choose_spec.2
    have hmap : (N.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ C)).carrier =
        (D • ·) '' N.carrier := by
      rw [HalfPlaneLine.realGLMap_carrier]
      exact congrArg (fun F : ℍ → ℍ => F '' N.carrier) (funext hD).symm
    rw [← hmap]
    exact HalfPlaneLine.inter_subsingleton (hneLine D).symm
  have hforce (D : G) (hcross : (L₀.carrier ∩ (D • ·) '' N.carrier).Nonempty) :
      ∃ s t : ℝ, f s = D • H t := by
    obtain ⟨C, hCG, hD⟩ := sharedArc_deck_is_matrix M hp D
    let E := C * B * C⁻¹
    have hE : realSLMobius E ≠ 1 := hSL_nontrivial_conjugation B C hB
    have htE : 4 < (Matrix.trace E.val) ^ 2 := by
      dsimp only [E]
      rwa [hSL_trace_conjugation]
    have haxis : (hHyperbolicAxis E hE htE).carrier = (D • ·) '' N.carrier := by
      rw [hHyperbolicAxis_conjugation B C hB htB, HalfPlaneLine.realGLMap_carrier]
      exact congrArg (fun F : ℍ → ℍ => F '' N.carrier) (funext hD).symm
    have hne : L₀ ≠ hHyperbolicAxis E hE htE := by
      intro he
      apply hneq
      rw [← hprojL, ← hprojN, he, haxis, ← image_comp]
      exact congrArg (fun F : ℍ → X => F '' N.carrier) (funext (deck.proj_smul D))
    let K := range (fun t : ℝ => D • H t)
    have hK : IsConnected K := isConnected_range ((D.val.continuous).comp hH)
    have hKinv (z : ℍ) : E • z ∈ K ↔ z ∈ K := by
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨t - 1, ?_⟩
        apply MulAction.injective E
        have hper : E • (D • H (t - 1)) = D • H t := by
          rw [hD, hD]
          simp only [E, mul_smul, inv_smul_smul]
          rw [← hHper]
          congr 2
          ring
        exact hper.trans ht
      · rintro ⟨t, rfl⟩
        refine ⟨t + 1, ?_⟩
        change D • H (t + 1) = E • (D • H t)
        rw [hD, hD, hHper]
        simp only [E, mul_smul, inv_smul_smul]
    obtain ⟨z, ⟨t, ht⟩, hz⟩ := connected_invariant_inter_of_hyperbolic_axis_crossing
      E hE htE L₀ hne (haxis.symm ▸ hcross) K hK hKinv
    obtain ⟨s, hs⟩ := hfrange.symm ▸ hz
    exact ⟨s, t, hs.trans ht.symm⟩
  obtain ⟨t₀, ht₀⟩ := hLproj ⟨H 0, hHL, rfl⟩
  obtain ⟨C, hCG, hC⟩ := (hp.2.2.2 (f t₀) (H 0)).mp ((hfp t₀).trans ht₀)
  let J : G := sourceDeck C hCG
  have hJline : L₀.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ C) = L := by
    apply q.complete_lift_line_unique hq _ _ (H 0) ?_ hHL ?_ hLproj
    · rw [HalfPlaneLine.realGLMap_carrier]
      exact ⟨f t₀, hfrange ▸ mem_range_self _, hC⟩
    · rw [HalfPlaneLine.realGLMap_carrier]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      change M.halfPlaneCover (C • v) ∈ range q.curve
      rw [LiZhongQC.s30a_p_smul hp hCG]
      exact hprojL.le ⟨v, hv, rfl⟩
  have hJL : L.carrier = (J • ·) '' L₀.carrier := by
    rw [← hJline, HalfPlaneLine.realGLMap_carrier]
    rfl
  rw [← hprojL, ← hprojN]
  apply projected_intersection_encard_le_shared_lift p (fun D z => deck.proj_smul D z)
    (fun z w hzw => covering_exists_deck_map M.halfPlaneCover_covering z w hzw)
    (fun D z hz => Auxiliary.Topology.covering_deck_fixedPoint_eq_one
      M.halfPlaneCover_covering D z hz)
    a b J L₀.carrier N.carrier hL₀ hN hunique c₀.val c c₀.property.1 hc f H hfrange
  · intro t
    exact (hfp t).trans (hc₀param t).symm
  · exact hHproj
  · exact hfper
  · exact hHper
  · exact hforce
  · intro t ht hpHt
    exact (hpieces t ht (hprojL ▸ hpHt)).imp (fun h => hJL ▸ h) id

end LowDimensionalTopology.Geometry.Surfaces
