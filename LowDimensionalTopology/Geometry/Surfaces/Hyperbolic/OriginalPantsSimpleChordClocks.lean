/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnnularGroupLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnnularStandardPairClocks

/-! Exact signed clocks on the two given original complete boundary lifts of
an actual simple chord, retaining projected ordinary seam feet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R} {P : Set X} {z : M.discCover ⁻¹' P}
namespace OriginalPantsAnnularClockLift
variable (T : OriginalPantsAnnularClockLift M P z)
local notation "S" => annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr
local notation "H" => annularHalfCuffLength T.E T.r T.x T.hE T.hr
local notation "G" => annularPairReflectionGroup T.E T.r T.x (zero_lt_one.trans T.hE) T.hr

/-- Classify one actual original chord, choose the standard pair's clocks,
and pull them back through both actual isometries. Native deck invariance
removes the classification group element from both original projected feet. -/
theorem simple_chord_clocks
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (A B L : HalfPlaneLine)
    (hs : ∀ D : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ u : ℍ, M.halfPlaneCover (D • u) = M.halfPlaneCover u) →
      Disjoint L.carrier ((D • · : ℍ → ℍ) '' L.carrier) ∨
        (D • · : ℍ → ℍ) '' L.carrier = L.carrier)
    (hA : A.carrier ⊆ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm z.val)))
    (hB : B.carrier ⊆ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm z.val)))
    (hd : Disjoint A.carrier B.carrier) (x y : ℍ)
    (hx : x ∈ A.carrier) (hy : y ∈ B.carrier) (hxL : x ∈ L.carrier) (hyL : y ∈ L.carrier) :
    ∃ (i j k : Fin 3) (α β : ℝ → ℍ), IsHGeodesicParam α ∧ IsHGeodesicParam β ∧
      range α = A.carrier ∧ range β = B.carrier ∧
      (∃ l : Fin 6, M.halfPlaneCover (α 0) = T.project (T.model.halfPlaneCover (![p12,p21,p23,p32,p31,p13] l))) ∧
      (∃ l : Fin 6, M.halfPlaneCover (β 0) = T.project (T.model.halfPlaneCover (![p12,p21,p23,p32,p31,p13] l))) ∧
      ((∀ u v : ℝ, Real.cosh (dist (α u) (β v)) = Real.cosh (u - v) +
        pantsSeamCoefficient (H i) (H j) (H k) * Real.cosh u * Real.cosh v) ∨
       (∀ u v : ℝ, Real.cosh (dist (α u) (β v)) = Real.cosh (u - v) +
        2 * pantsReturnProfile (H i) (H j) (H k) u * pantsReturnProfile (H i) (H j) (H k) v)) := by
  have hsimple := T.simpleLineModulo_pullback L hs
  have hfrontA := T.toAnnularLine_frontier A hA
  have hfrontB := T.toAnnularLine_frontier B hB
  have hdis : Disjoint (T.toAnnularLine A).carrier (T.toAnnularLine B).carrier := by
    rw [T.toAnnularLine_carrier, T.toAnnularLine_carrier]
    exact disjoint_image_of_injective (isometry_smul ℍ T.matrix).injective hd
  have hmem (D : HalfPlaneLine) (w : ℍ) (hw : w ∈ D.carrier) :
      T.matrix • w ∈ (T.toAnnularLine D).carrier := by
    rw [T.toAnnularLine_carrier]
    exact ⟨w, hw, rfl⟩
  obtain ⟨g, hg, hstd⟩ := annularSixFeet_simple_chord T.E T.r T.x T.hE T.hr T.hin T.hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
    (T.toAnnularLine A) (T.toAnnularLine B) (T.toAnnularLine L) hsimple hfrontA hfrontB hdis
    (hmem A x hx) (hmem B y hy) (hmem L x hxL) (hmem L y hyL)
  obtain ⟨i, j, k, α, β, hα, hβ, hαr, hβr, hαf, hβf, hform⟩ :=
    annularSixFeet_standard_pair_clocks T.E T.r T.x T.hE T.hr T.hin T.hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
      (g '' (T.toAnnularLine A).carrier) (g '' (T.toAnnularLine B).carrier) hstd
  let α' : ℝ → ℍ := T.lift ∘ g.symm ∘ α
  let β' : ℝ → ℍ := T.lift ∘ g.symm ∘ β
  have hα'r : range α' = A.carrier := by
    change range (T.lift ∘ (g.symm ∘ α)) = _
    have hi : range (g.symm ∘ α) = (T.toAnnularLine A).carrier := by
      rw [range_comp, hαr, image_image]
      simp only [g.symm_apply_apply, Set.image_id']
    rw [range_comp, hi]
    exact T.lift_toAnnularLine A
  have hβ'r : range β' = B.carrier := by
    change range (T.lift ∘ (g.symm ∘ β)) = _
    have hi : range (g.symm ∘ β) = (T.toAnnularLine B).carrier := by
      rw [range_comp, hβr, image_image]
      simp only [g.symm_apply_apply, Set.image_id']
    rw [range_comp, hi]
    exact T.lift_toAnnularLine B
  have hgcover (w : ℍ) : T.model.halfPlaneCover (g.symm w) = T.model.halfPlaneCover w :=
    annularNativeGroup_original_cover_invariant T.E T.r T.x T.hE T.hr T.hin T.hout g.symm ((G).inv_mem hg) w
  have hfeet (δ : ℝ → ℍ)
      (hf : ∃ l : Fin 6, T.model.halfPlaneCover (δ 0) =
        T.model.halfPlaneCover (![p12,p21,p23,p32,p31,p13] l)) :
      ∃ l : Fin 6, M.halfPlaneCover (T.lift (g.symm (δ 0))) =
        T.project (T.model.halfPlaneCover (![p12,p21,p23,p32,p31,p13] l)) := by
    obtain ⟨l, hl⟩ := hf
    refine ⟨l, ?_⟩
    exact (T.lift_cover _).trans ((congrArg T.project (hgcover _)).trans (congrArg T.project hl))
  have hdist (u v : ℝ) : dist (α' u) (β' v) = dist (α u) (β v) := by
    change dist (T.lift (g.symm (α u))) (T.lift (g.symm (β v))) = _
    rw [T.lift_dist, g.symm.dist_eq]
  refine ⟨i, j, k, α', β',
    ⟨T.lift_isometry.comp (g.symm.isometry.comp hα.1), hα'r.symm ▸ A.isHLine⟩,
    ⟨T.lift_isometry.comp (g.symm.isometry.comp hβ.1), hβ'r.symm ▸ B.isHLine⟩,
    hα'r, hβ'r, hfeet α hαf, hfeet β hβf, ?_⟩
  rcases hform with hform | hform
  · left
    intro u v
    rw [hdist]
    exact hform u v
  · right
    intro u v
    rw [hdist]
    exact hform u v

end OriginalPantsAnnularClockLift
end LowDimensionalTopology.Geometry.Surfaces
