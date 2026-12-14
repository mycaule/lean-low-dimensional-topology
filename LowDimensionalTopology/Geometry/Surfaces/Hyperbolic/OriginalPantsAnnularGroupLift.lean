/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnnularChamberLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicDeckLine
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDiscPeriodPrimitivity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsFoldedChord

/-! The actual native annular group maps into the actual original ambient
deck group. Simplicity of a given original complete geodesic transfers to it. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Mobius

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R} {P : Set X} {z : M.discCover ⁻¹' P}
namespace OriginalPantsAnnularClockLift
variable (T : OriginalPantsAnnularClockLift M P z)
local notation "G" => annularPairReflectionGroup T.E T.r T.x (zero_lt_one.trans T.hE) T.hr

/-- Every element of the full original native pair-product group becomes a
literal SL ambient deck transformation, in the actual original disc group. -/
theorem nativeGroup_conjugate_deck (g : ℍ ≃ᵢ ℍ) (hg : g ∈ G) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ u : ℍ, B • u = T.lift (g (T.matrix • u))) ∧
      (∀ u : ℍ, M.halfPlaneCover (B • u) = M.halfPlaneCover u) ∧
      cayleyMobius * realSLMobius B * cayleyMobius⁻¹ ∈ M.group := by
  obtain ⟨A, hA⟩ := annularPairReflectionGroup_le_conformal T.E T.r T.x
    (zero_lt_one.trans T.hE) T.hr hg
  let B := T.matrix⁻¹ * A * T.matrix
  have he (u : ℍ) : B • u = T.lift (g (T.matrix • u)) := by
    rw [← hA]
    change (T.matrix⁻¹ * A * T.matrix) • u = T.matrix⁻¹ • (A • (T.matrix • u))
    rw [mul_smul, mul_smul]
  have hd (u : ℍ) : M.halfPlaneCover (B • u) = M.halfPlaneCover u := by
    have hc : T.model.halfPlaneCover (g (T.matrix • u)) = T.model.halfPlaneCover (T.matrix • u) :=
      annularNativeGroup_original_cover_invariant T.E T.r T.x T.hE T.hr T.hin T.hout g hg _
    calc
      _ = M.halfPlaneCover (T.lift (g (T.matrix • u))) := congrArg M.halfPlaneCover (he u)
      _ = T.project (T.model.halfPlaneCover (g (T.matrix • u))) := T.lift_cover _
      _ = T.project (T.model.halfPlaneCover (T.matrix • u)) := congrArg T.project hc
      _ = M.halfPlaneCover (T.lift (T.matrix • u)) := (T.lift_cover _).symm
      _ = M.halfPlaneCover u := by simp only [lift, inv_smul_smul]
  exact ⟨B, he, hd, M.cayley_conjugate_mem_group_of_deck B hd⟩

/-- Simplicity under all genuine original SL decks implies simplicity in
the exact annular group after the concrete original comparison. -/
theorem simpleLineModulo_pullback (L : HalfPlaneLine)
    (hs : ∀ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ u : ℍ, M.halfPlaneCover (B • u) = M.halfPlaneCover u) →
      Disjoint L.carrier ((B • · : ℍ → ℍ) '' L.carrier) ∨
        (B • · : ℍ → ℍ) '' L.carrier = L.carrier) :
    SimpleLineModulo G (T.toAnnularLine L) := by
  intro g hg
  obtain ⟨B, he, hd, _hm⟩ := T.nativeGroup_conjugate_deck g hg
  have hcomm (u : ℍ) : T.matrix • (B • u) = g (T.matrix • u) := by
    have hh := congrArg (fun v : ℍ => T.matrix • v) (he u)
    simpa only [lift, smul_inv_smul] using hh
  have himage : g '' ((T.matrix • · : ℍ → ℍ) '' L.carrier) =
      (T.matrix • · : ℍ → ℍ) '' ((B • · : ℍ → ℍ) '' L.carrier) := by
    rw [image_image, image_image]
    congr 1
    funext u
    exact (hcomm u).symm
  rw [T.toAnnularLine_carrier, himage]
  exact (hs B hd).imp (disjoint_image_of_injective (isometry_smul ℍ T.matrix).injective)
    (congrArg (Set.image (T.matrix • · : ℍ → ℍ)))

/-- A complete lift of a given actual original simple closed geodesic is
simple modulo the entire actual annular group after this comparison. -/
theorem simpleLineModulo_of_original_simple (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L : HalfPlaneLine) (hL : M.halfPlaneCover '' L.carrier ⊆ range q.curve) :
    SimpleLineModulo G (T.toAnnularLine L) := by
  apply T.simpleLineModulo_pullback L
  intro B hB
  exact q.complete_lift_line_deck_simple hq L hL B hB

end OriginalPantsAnnularClockLift
end LowDimensionalTopology.Geometry.Surfaces
