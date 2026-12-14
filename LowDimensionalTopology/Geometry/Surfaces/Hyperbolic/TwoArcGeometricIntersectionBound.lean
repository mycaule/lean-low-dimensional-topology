/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.CircleFullLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SharedArcGeodesicIntersectionCount
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleClosedGeodesicRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicGeometricIntersection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHyperbolicLoopEssentiality

/-! Geometric intersection bounds for a circle sharing a geodesic subarc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Teichmuller

/-- The actual specified lift determines a hyperbolic full-period covering
matrix of the same circle, with the specified endpoints. -/
theorem exists_hyperbolic_cover_of_circle_lift
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [CompactSpace X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : LiZhongQC.IsUniformization Γ p) (c : EssentialSimpleCircle X)
    (F : C(I, ℍ)) (hF : ∀ t, p (F t) = c.val (Circle.expLoop t)) :
    ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hBG : B ∈ Γ)
      (_hB : realSLMobius B ≠ 1) (_htB : 4 < (Matrix.trace B.val) ^ 2),
      LiZhongQC.Covers p B (circleRepresentativeLoop c.val) ∧ F 1 = B • F 0 := by
  have h01 : p (F 0) = p (F 1) := by rw [hF, hF]; simp
  obtain ⟨B, hBG, hend⟩ := (hp.2.2.2 (F 0) (F 1)).mp h01
  let δ : Path (F 0) (B • F 0) := ⟨F, rfl, hend.symm⟩
  have hcov : LiZhongQC.Covers p B (circleRepresentativeLoop c.val) := by
    refine ⟨δ.extend, δ.continuous_extend.continuousOn, ?_, ?_⟩
    · intro t ht
      rw [Path.extend_apply _ ht, Path.extend_apply _ ht]
      exact hF ⟨t, ht⟩
    · simp only [Path.extend_zero, Path.extend_one]
  have hB : realSLMobius B ≠ 1 := fun he => essentialSimpleCircle_loop_not_null c
    ((isNullHomotopicLoop_iff_cover_eq_one hp hBG hcov).mpr he)
  have h1 : B ≠ 1 := fun he => hB (by rw [he, map_one])
  have hm1 : B ≠ -1 := fun he => hB (by rw [he, realSLMobius_neg, map_one])
  have hhyp := LiZhongQC.s27f_hyp hp hBG h1 hm1
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by
    rw [Matrix.trace_fin_two]
    nlinarith [sq_abs (B 0 0 + B 1 1)]
  exact ⟨B, hBG, hB, htB, hcov, hend.symm⟩

/-- A circle whose lift follows one cuff lift on its first half has geometric
intersection at most the actual second-half crossings plus one. -/
theorem geometricIntersectionNumber_le_of_shared_lift
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (a c : EssentialSimpleCircle X) (ha : range a.val = range q.curve)
    (F : C(I, ℍ)) (hF : ∀ t, M.halfPlaneCover (F t) = c.val (Circle.expLoop t))
    (L : HalfPlaneLine) (hL : M.halfPlaneCover '' L.carrier ⊆ range q.curve)
    (hfirst : ∀ t : I, (t : ℝ) ≤ 1 / 2 → F t ∈ L.carrier)
    (S : Set X) (hS : S.Finite)
    (hsecond : ∀ t : I, 1 / 2 < (t : ℝ) →
      M.halfPlaneCover (F t) ∈ range q.curve → M.halfPlaneCover (F t) ∈ S) :
    geometricIntersectionNumber R hg hgenus hGeom a.freeClass c.freeClass ≤ S.ncard + 1 := by
  let := R.compactSpace
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨B, hBG, hB, htB, hcovB, hend⟩ := exists_hyperbolic_cover_of_circle_lift hp c F hF
  have hs := Fuchsian.isSimple_of_covers_embeddedCircle hp c.val c.property.1 B hBG hB htB hcovB
  have hprim := Fuchsian.isPrimitive_of_covers_embeddedCircle hp c.val c.property.1 B hBG hB htB hcovB
  obtain ⟨r, hcovr, hr⟩ :=
    M.exists_original_simple_closed_geodesic_of_simple_primitive_deck hp B hBG hB htB hs hprim
  obtain ⟨d, _hdparam, hdrange, hdfree⟩ := r.exists_essentialSimpleCircle_parameter hr
  have hcfree : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) r.toLoop :=
    LiZhongQC.s30a_fh_of_conj hp hBG Γ.one_mem (κ := 1) (fun z => by simp) hcovB hcovr
  have hdc : d.freeClass = c.freeClass := by
    apply (EssentialSimpleCircle.freeClass_eq_iff d c).mpr
    exact Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff d.val c.val).mp
      (LiZhongQC.s30b_fh_trans hdfree (LiZhongQC.s30b_fh_symm hcfree)))
  by_cases heq : range q.curve = range r.curve
  · have hac : a.freeClass = c.freeClass :=
      (a.freeClass_eq_of_range_eq d (ha.trans (heq.trans hdrange.symm))).trans hdc
    rw [hac, geometricIntersectionNumber_self]
    exact Nat.zero_le _
  let b : deck M.halfPlaneCover :=
    ⟨(hSLIsometry B).toHomeomorph, funext (LiZhongQC.s30a_p_smul hp hBG)⟩
  obtain ⟨H, hH, hHper, hHproj, hunit⟩ := exists_full_equivariant_circle_lift
    M.halfPlaneCover (fun D z => deck.proj_smul D z) c.val F hF b hend
  have hcount := q.intersection_encard_le_shared_periodic_lift hp r hq heq c.val c.property.1
    B hBG hB htB hcovr H hH hHproj hHper L
    (by rw [← show ((0 : I) : ℝ) = 0 from rfl, hunit]; exact hfirst 0 (by norm_num)) hL S
    (by
      intro t ht hqt
      let u : I := ⟨t, ht⟩
      have hu : H t = F u := hunit u
      rw [hu] at hqt ⊢
      by_cases hhalf : t ≤ 1 / 2
      · exact Or.inl (hfirst u hhalf)
      · exact Or.inr (hsecond u (lt_of_not_ge hhalf) hqt))
  apply ENat.natCast_le_natCast.mp
  calc
    (geometricIntersectionNumber R hg hgenus hGeom a.freeClass c.freeClass : ℕ∞) =
        geometricIntersectionNumberENat a.freeClass c.freeClass :=
      natCast_geometricIntersectionNumber R hg hgenus hGeom _ _
    _ ≤ (range a.val ∩ range d.val).encard :=
      geometricIntersectionNumberENat_le _ _ a d rfl hdc
    _ = (range q.curve ∩ range r.curve).encard := by rw [ha, hdrange]
    _ ≤ S.encard + 1 := hcount
    _ = ((S.ncard + 1 : ℕ) : ℕ∞) := by rw [hS.cast_ncard_eq.symm]; simp

end LowDimensionalTopology.Geometry.Surfaces
