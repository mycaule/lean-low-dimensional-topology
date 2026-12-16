/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularTransverseLengthPaths
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNThreeBlockData
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTwistCurve

/-! The selected original transverse length depends only on all cuff
lengths and its own full real angle. Actual angular paths set the other
angles one at a time while retaining that same full marked transverse
length; original marked rigidity identifies the final prescribed point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Surfaces.HandlePresentation

/-- The full original other-twists invariance proposition follows from
the actual three-block support and the constructed raw angular paths.
No transverse locality or disjointness certificate is an extra premise. -/
theorem originalFNTransverseOtherTwistsInvariant_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc) (T : OriginalFNThreeBlockData D₀)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ)) :
    (∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j) →
    (∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j) →
    ∀ (j : Fin (3 * g - 3)) (t u : nativeFrickeImage hA),
      (originalFNRealCoordinateMap R hg hgenus hA D₀ Θ t).1 =
        (originalFNRealCoordinateMap R hg hgenus hA D₀ Θ u).1 →
      (originalFNRealCoordinateMap R hg hgenus hA D₀ Θ t).2 j =
        (originalFNRealCoordinateMap R hg hgenus hA D₀ Θ u).2 j →
      frickeGeodesicLength R hg hgenus hA (T.tau0 j).toLoop t =
        frickeGeodesicLength R hg hgenus hA (T.tau0 j).toLoop u := by
  classical
  intro hφ hΘ j t u hlength hangle
  let := nativeFrickeTopology hA
  let F := originalFNRealCoordinateMap R hg hgenus hA D₀ Θ
  let L := frickeGeodesicLength R hg hgenus hA (T.tau0 j).toLoop
  have hfill (s : Finset (Fin (3 * g - 3))) : j ∉ s →
      ∃ y : nativeFrickeImage hA, (F y).1 = (F t).1 ∧
        (∀ k, (F y).2 k = if k ∈ s then (F u).2 k else (F t).2 k) ∧ L y = L t := by
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨t, rfl, fun _ => by simp only [Finset.notMem_empty, ite_false], rfl⟩
    | @insert k s _hks ih =>
      intro hjs
      have hkj : k ≠ j := by
        intro he
        exact hjs (he ▸ Finset.mem_insert_self k s)
      obtain ⟨y, hylen, hyangles, hyL⟩ := ih (fun hj => hjs (Finset.mem_insert_of_mem hj))
      obtain ⟨z, hz, hzL⟩ :=
        AngularTwist.OriginalFNThreeBlockData.exists_other_real_angle_preserving_tau0_length
          R hg hgenus hA D₀ φ Θ hφ hΘ T j k hkj y ((F u).2 k)
      refine ⟨z, (congrArg Prod.fst hz).trans hylen, ?_, hzL.trans hyL⟩
      intro l
      have hzl := congrArg (fun v :
          (Fin (3 * g - 3) → Ioi (0 : ℝ)) × (Fin (3 * g - 3) → ℝ) => v.2 l) hz
      change (F z).2 l = Function.update (F y).2 k ((F u).2 k) l at hzl
      rw [hzl]
      by_cases hlk : l = k
      · subst l
        simp only [Function.update_self, Finset.mem_insert_self, ite_true]
      · rw [Function.update_of_ne hlk, hyangles l]
        simp only [Finset.mem_insert, hlk, false_or]
  obtain ⟨y, hylen, hyangles, hyL⟩ := hfill (Finset.univ.erase j) (by simp)
  have hyangle : (F y).2 = (F u).2 := by
    funext k
    by_cases hkj : k = j
    · subst k
      have hh : (F y).2 j = (F t).2 j := by
        simpa only [Finset.notMem_erase, ite_false] using hyangles j
      exact hh.trans hangle
    · simpa only [Finset.mem_erase, ne_eq, hkj, not_false_eq_true,
        Finset.mem_univ, and_self, ite_true] using hyangles k
  have hyu : y = u :=
    (originalFNRealCoordinateMap_isHomeomorph R hg hgenus hA D₀
      φ Θ hφ hΘ).injective (Prod.ext (hylen.trans hlength) hyangle)
  exact hyL.symm.trans (congrArg L hyu)

end LowDimensionalTopology.Geometry.Teichmuller
