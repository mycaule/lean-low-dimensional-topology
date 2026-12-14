/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteTypeWholeModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteTypeStabilizer
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.ClosedHyperbolicExistence
public import LowDimensionalTopology.Geometry.Surfaces.Topology.TorusFundamentalGroup

/-! An original negatively Euler surface cannot be a homotopy retract of a closed surface of genus zero or one. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open scoped ContinuousMap
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}

/-- A homotopy left inverse suffices for injectivity on actual loop classes. -/
theorem fundamentalGroup_map_injective_of_homotopy_left_inverse
    (f : C(S, X)) (r : C(X, S)) (h : (r.comp f).Homotopic (ContinuousMap.id S)) (s : S) :
    Function.Injective (FundamentalGroup.map f s) := by
  let E : S ≃ₕ S := ⟨r.comp f, ContinuousMap.id S, h, h⟩
  intro a b hab
  apply (E.fundamentalGroup_map_bijective s).1
  have hc (p : FundamentalGroup S s) :
      FundamentalGroup.map E.toFun s p =
        FundamentalGroup.map r (f s) (FundamentalGroup.map f s p) := by
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.map p.asHom (r.comp f)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map p.asHom f) r)
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective p.asHom
    rw [← hl]
    rfl
  rw [hc, hc, hab]

/-- Noncommuting loops on the given carrier, including when the original
surface is retained as one sheet of its geodesic double. -/
theorem OriginalCompleteGeodesicBoundaryMetric.not_fundamentalGroup_commute
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hnegative : OriginalNegativeEulerBetti S) (s : S) :
    ¬ ∀ a b : FundamentalGroup S s, Commute a b := by
  rcases Set.eq_empty_or_nonempty (U : Set S)ᶜ with hB | hB
  · obtain ⟨R, M, _⟩ := G.exists_boundaryless_hyperbolic_model hB
    exact IsHyperbolicType.not_fundamentalGroup_commute_of_negative_betti R
      ((isHyperbolicType_iff_nonempty_model R).mpr ⟨M⟩) hnegative s
  · let input := G.withNonemptyBoundary hB
    let E := input.stabilizerFundamentalGroupEquiv s
    intro h
    apply IsHyperbolicType.not_fundamentalGroup_commute_of_negative_betti
      input.stabilizerRiemannSurface
      ((isHyperbolicType_iff_nonempty_model _).mpr ⟨input.stabilizerModel⟩)
      (hnegative.homotopyEquiv input.stabilizerHomotopyEquiv) (input.stabilizerInclusion s)
    intro a b
    exact Commute.of_map E.symm.injective (h (E.symm a) (E.symm b))

/-- The closed containing surface has genus at least two as soon as it
admits an original negative-Betti surface as a homotopy retract. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_genus_ge_two_of_homotopy_retract
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hnegative : OriginalNegativeEulerBetti S) (R : ClosedRiemannSurface X)
    (f : C(S, X)) (r : C(X, S)) (h : (r.comp f).Homotopic (ContinuousMap.id S)) :
    ∃ g : ℕ, 2 ≤ g ∧ R.HasGenus g := by
  obtain ⟨g, hg⟩ := R.exists_hasGenus
  refine ⟨g, ?_, hg⟩
  let := G.connected
  let s := Classical.choice (inferInstance : Nonempty S)
  have hi := fundamentalGroup_map_injective_of_homotopy_left_inverse f r h s
  by_contra hlt
  apply G.not_fundamentalGroup_commute hnegative s
  intro a b
  apply Commute.of_map hi
  have hsmall : g = 0 ∨ g = 1 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨e⟩ := hasTopologicalGenus_zero_iff.mp hg
    let E : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
    let := riemannSphere_simplyConnected
    let := (e.trans E.symm).toHomotopyEquiv.simplyConnectedSpace
    exact Subsingleton.elim _ _
  · obtain ⟨e⟩ := hasTopologicalGenus_one_iff.mp hg
    let J := fundamentalGroupHomeomorphMulEquiv e (f s)
    exact Commute.of_map J.injective (torusProductFundamentalGroup_commute _ _ _)


end LowDimensionalTopology.Geometry.Surfaces
