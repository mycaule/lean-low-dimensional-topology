/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteAnalyticDoubleRetract

/-! A finite conformal deletion presentation embeds the same original carrier
in one fixed closed Riemann surface, with a continuous homotopy left inverse. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces

/-- A fixed closed analytic receiving surface retains all circle maps and their
free classes on the original carrier. -/
def HasCompactAnalyticHomotopyEmbedding (S : Type) [TopologicalSpace S] : Prop :=
  ∃ Y : Type, ∃ tY : TopologicalSpace Y, let := tY
    ∃ _R : ClosedRiemannSurface Y, ∃ j : C(S, Y), ∃ r : C(Y, S),
      Function.Injective j ∧ (r.comp j).Homotopic (ContinuousMap.id S)

private theorem homotopy_split_comp
    {S X Y : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    (j : C(S, X)) (r : C(X, S)) (f : C(X, Y)) (s : C(Y, X))
    (hj : (r.comp j).Homotopic (ContinuousMap.id S))
    (hf : (s.comp f).Homotopic (ContinuousMap.id X)) :
    ((r.comp s).comp (f.comp j)).Homotopic (ContinuousMap.id S) := by
  have hh := ((ContinuousMap.Homotopic.refl r).comp hf).comp (ContinuousMap.Homotopic.refl j)
  have h : ((r.comp s).comp (f.comp j)).Homotopic (r.comp j) := by
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using hh
  exact h.trans hj

theorem FiniteRetainedBoundaryData.hasCompactAnalyticHomotopyEmbedding
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (D : FiniteRetainedBoundaryData R) : HasCompactAnalyticHomotopyEmbedding D.Carrier := by
  classical
  have hi : Function.Injective D.centerPuncturedInclusion := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : D.CenterPunctured => z.val) h)
  by_cases hzero : D.centerPunctures = ∅
  · let H : D.CenterPunctured ≃ₜ X := D.centerPuncturedHomeomorph.trans
      ((Homeomorph.setCongr (show ((D.centerPunctures : Set X)ᶜ) = univ by rw [hzero]; simp)).trans
        (Homeomorph.Set.univ X))
    let j : C(D.Carrier, X) := (H : C(D.CenterPunctured, X)).comp D.centerPuncturedInclusion
    let r : C(X, D.Carrier) := D.radialRetraction.comp (H.symm : C(X, D.CenterPunctured))
    refine ⟨X, inferInstance, R, j, r, H.injective.comp hi, ?_⟩
    have he : r.comp j = ContinuousMap.id D.Carrier := by
      apply ContinuousMap.ext
      intro x
      change D.radialRetraction (H.symm (H (D.centerPuncturedInclusion x))) = x
      rw [H.symm_apply_apply, D.radialRetraction_inclusion]
    rw [he]
  · obtain ⟨E, hP, hcent, hA⟩ := R.exists_analyticRetainedBoundaryData D.centerPunctures
    have hb : 0 < E.circleCount := by
      by_contra hn
      have hc : E.circleCount = 0 := by omega
      have hE : E.centerPunctures = ∅ := by
        simp only [FiniteRetainedBoundaryData.centerPunctures, hP, Finset.empty_union]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨i, _, _⟩ := Finset.mem_image.mp hx
        exact Fin.elim0 (hc ▸ i)
      exact hzero (hcent.symm.trans hE)
    let H : D.CenterPunctured ≃ₜ E.CenterPunctured := D.centerPuncturedHomeomorph.trans
      ((Homeomorph.setCongr (show ((D.centerPunctures : Set X)ᶜ) =
        (E.centerPunctures : Set X)ᶜ by rw [hcent])).trans E.centerPuncturedHomeomorph.symm)
    let j : C(D.Carrier, E.CenterPunctured) :=
      (H : C(D.CenterPunctured, E.CenterPunctured)).comp D.centerPuncturedInclusion
    let r : C(E.CenterPunctured, D.Carrier) :=
      D.radialRetraction.comp (H.symm : C(E.CenterPunctured, D.CenterPunctured))
    have hjr : (r.comp j).Homotopic (ContinuousMap.id D.Carrier) := by
      have he : r.comp j = ContinuousMap.id D.Carrier := by
        apply ContinuousMap.ext
        intro x
        change D.radialRetraction (H.symm (H (D.centerPuncturedInclusion x))) = x
        rw [H.symm_apply_apply, D.radialRetraction_inclusion]
      rw [he]
    refine ⟨(E.roundFamily hA).collars.Double, inferInstance,
      E.analyticCompactDouble hP hA hb, (E.doubleEmbedding hA).comp j,
      r.comp (E.doubleRetraction hP hA),
      (E.doubleEmbedding_injective hA).comp (H.injective.comp hi), ?_⟩
    exact homotopy_split_comp j r (E.doubleEmbedding hA) (E.doubleRetraction hP hA)
      hjr (E.doubleEmbedding_homotopy_left_inverse hP hA)

/-- The fixed receiving surface depends only on the original finite presentation,
so the same finite bound applies to all its prescribed curve families. -/
theorem HasFiniteRetainedConformalPresentation.hasCompactAnalyticHomotopyEmbedding
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (hfinite : HasFiniteRetainedConformalPresentation U A) : HasCompactAnalyticHomotopyEmbedding S := by
  obtain ⟨X, tX, R, D, E, _, _, _, _⟩ := hfinite
  let := tX
  obtain ⟨Y, tY, T, j, r, hj, hh⟩ := D.hasCompactAnalyticHomotopyEmbedding
  let := tY
  let f : C(S, Y) := j.comp (E.symm : C(S, D.Carrier))
  let s : C(Y, S) := (E : C(D.Carrier, S)).comp r
  refine ⟨Y, tY, T, f, s, hj.comp E.symm.injective, ?_⟩
  have hE : ((E : C(D.Carrier, S)).comp (E.symm : C(S, D.Carrier))).Homotopic
      (ContinuousMap.id S) := by
    have he : (E : C(D.Carrier, S)).comp (E.symm : C(S, D.Carrier)) = ContinuousMap.id S := by
      ext x
      exact E.apply_symm_apply x
    rw [he]
  exact homotopy_split_comp (E.symm : C(S, D.Carrier)) (E : C(D.Carrier, S)) j r hE hh

end LowDimensionalTopology.Geometry.Surfaces
