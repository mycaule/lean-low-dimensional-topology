/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularArbitraryTargetPath
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedRealizationExistence

/-! At every actual original marked target, finitely many genuine angular
deformations preserve all complete cuff lengths and set the entire SAME
real-angle vector to any prescribed value. The final original realization
and its complete marked transport are produced, with no gluing premise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Surfaces.HandlePresentation Hyperbolic

section Coordinates
variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
variable (D₀ : OriginalFNRealization M inc)
variable (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
variable (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
variable (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
  (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
  (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
  (j : Fin (3 * g - 3)),
  φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
    ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
variable (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)

include hgenus hAlt hφ hΘ

/-- Every coordinate axis through EVERY actual native Fricke point is
realized by the constructed raw angular deformation. Its parameter is
chosen from the nonzero actual angular speed, rather than postulated. -/
theorem OriginalFNRealization.exists_one_real_angle_at_fixed_lengths
    (x : nativeFrickeImage hA) (j : Fin (3 * g - 3)) (angle : ℝ) :
    ∃ y : nativeFrickeImage hA,
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ y =
        ((originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x).1,
          Function.update (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x).2 j angle) := by
  classical
  let := nativeFrickeTopology hA
  let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
  obtain ⟨m, hm⟩ := Quotient.exists_rep ((nativeFrickeHomeomorph hA hAlt).symm x)
  change TeichmullerSpace.mk m = (nativeFrickeHomeomorph hA hAlt).symm x at hm
  have hx : nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.mk m) = x := by
    rw [hm, (nativeFrickeHomeomorph hA hAlt).apply_symm_apply]
  let N := (chosenCanonicalModel hA m).model
  obtain ⟨⟨D₁, t₀₁⟩⟩ := D₀.exists_marked_realization hg hgenus m N
  obtain ⟨a, ha, δ, _hδ₀, hδ⟩ :=
    OriginalFNRealization.exists_constructed_angular_coordinate_path_at_target
      R hg hgenus hA hAlt D₀ φ Θ hφ hΘ m D₁ t₀₁ j
  let t := (angle - (F x).2 j) / a
  have harith : (F x).2 j + a * t = angle := by
    dsimp only [t]
    field_simp
    ring
  refine ⟨nativeFrickeHomeomorph hA hAlt (δ t), ?_⟩
  have hh := hδ t
  rw [hx] at hh
  exact hh.trans (by rw [harith])

/-- Finitely many actual angular deformations set the entire original
full real-angle vector at any initial point, preserving every full length.
No coordinate-axis existence premise, branch change or FN surjectivity
hypothesis is used. -/
theorem OriginalFNRealization.exists_full_real_angles_at_fixed_lengths
    (x : nativeFrickeImage hA) (angles : Fin (3 * g - 3) → ℝ) :
    ∃ y : nativeFrickeImage hA,
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ y =
        ((originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x).1, angles) := by
  classical
  let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
  have hfill (s : Finset (Fin (3 * g - 3))) :
      ∃ y : nativeFrickeImage hA, (F y).1 = (F x).1 ∧
        ∀ k, (F y).2 k = if k ∈ s then angles k else (F x).2 k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, rfl, fun _ => by simp only [Finset.notMem_empty, ite_false]⟩
    | @insert j s _hjs ih =>
      obtain ⟨y, hylen, hyangles⟩ := ih
      obtain ⟨z, hz⟩ := OriginalFNRealization.exists_one_real_angle_at_fixed_lengths
        R hg hgenus hA hAlt D₀ φ Θ hφ hΘ y j (angles j)
      refine ⟨z, (congrArg Prod.fst hz).trans hylen, ?_⟩
      intro k
      have hzk := congrArg (fun v :
          (Fin (3 * g - 3) → Set.Ioi (0 : ℝ)) × (Fin (3 * g - 3) → ℝ) => v.2 k) hz
      change (F z).2 k = Function.update (F y).2 j (angles j) k at hzk
      rw [hzk]
      by_cases hkj : k = j
      · subst k
        simp only [Function.update_self, Finset.mem_insert_self, ite_true]
      · rw [Function.update_of_ne hkj, hyangles k]
        simp only [Finset.mem_insert, hkj, false_or]
  obtain ⟨y, hylen, hyangles⟩ := hfill Finset.univ
  refine ⟨y, Prod.ext hylen (funext fun k => ?_)⟩
  simpa only [Finset.mem_univ, ite_true] using hyangles k

/-- Given any actual marked target, construct another actual target with
all its original full cuff lengths and any prescribed complete real-angle
vector in the SAME original continuous branch. The target model, complete
pants realization and original marked transport are outputs. -/
theorem OriginalFNRealization.exists_marked_target_with_full_real_angles
    (m : MarkedRiemannSurface.{0, 0} R)
    {N₁ : HyperbolicSurfaceModel m.surface.toRiemannSurface} (D₁ : OriginalFNRealization N₁ inc)
    (t₀₁ : OriginalFNMarkedTransport D₀ m D₁) (angles : Fin (3 * g - 3) → ℝ) :
    ∃ (n : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel n.surface.toRiemannSurface)
      (E : OriginalFNRealization N inc) (_t₀₂ : OriginalFNMarkedTransport D₀ n E),
      (∀ j, (E.cuff j).length.toReal = (D₁.cuff j).length.toReal) ∧
        Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
          ⟨TeichmullerSpace.mk n, rfl⟩⟩ = angles := by
  let := nativeFrickeTopology hA
  let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
  let x := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.mk m)
  obtain ⟨y, hy⟩ := OriginalFNRealization.exists_full_real_angles_at_fixed_lengths
    R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x angles
  obtain ⟨n, hn⟩ := Quotient.exists_rep ((nativeFrickeHomeomorph hA hAlt).symm y)
  change TeichmullerSpace.mk n = (nativeFrickeHomeomorph hA hAlt).symm y at hn
  have hny : nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.mk n) = y := by
    rw [hn, (nativeFrickeHomeomorph hA hAlt).apply_symm_apply]
  let N := (chosenCanonicalModel hA n).model
  obtain ⟨⟨E, t₀₂⟩⟩ := D₀.exists_marked_realization hg hgenus n N
  have hvalues : F (nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.mk n)) = ((F x).1, angles) :=
    by rw [hny]; exact hy
  have hcoordinates := originalFNRealCoordinateMap_analytic_and_coordinates_from_reference
    R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
  refine ⟨n, N, E, t₀₂, ?_, ?_⟩
  · intro j
    exact ((hcoordinates.2 n N E t₀₂ j).1).symm.trans
      ((congrArg (fun v :
        (Fin (3 * g - 3) → Set.Ioi (0 : ℝ)) × (Fin (3 * g - 3) → ℝ) => (v.1 j : ℝ))
        hvalues).trans (hcoordinates.2 m N₁ D₁ t₀₁ j).1)
  · exact congrArg Prod.snd hvalues

end Coordinates
end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
