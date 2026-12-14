/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedPeripheralWordFamily
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.ParabolicReflectionPencils

/-!
# One fixed word system and one lift for the whole original deck group

All source peripheral pairs, original cuff periods and joining deck
transformations use the same actual marking-compatible covering lift.
Consequently their actual projective relations persist simultaneously on
every marked target.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius

/-- Intertwining of an actual SL action retains the inverse action too. -/
theorem original_SL_intertwiner_inv
    (H : ℍ → ℍ) (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hH : ∀ u, H (A • u) = B • H u) :
    ∀ u, H (A⁻¹ • u) = B⁻¹ • H u := by
  intro u
  apply (MulAction.injective B)
  change B • H (A⁻¹ • u) = B • (B⁻¹ • H u)
  rw [← hH, smul_inv_smul, smul_inv_smul]

/-- Intertwining retains the actual product of two source actions. -/
theorem original_SL_intertwiner_mul
    (H : ℍ → ℍ) (A B A' B' : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : ∀ u, H (A • u) = A' • H u)
    (hB : ∀ u, H (B • u) = B' • H u) :
    ∀ u, H ((A * B) • u) = (A' * B') • H u := by
  intro u
  simp only [mul_smul, hA, hB]

/-- The equality of projective source deck actions passes through a single
surjective actual covering intertwiner. -/
theorem original_SL_intertwiner_projective_eq
    (H : ℍ ≃ₜ ℍ) (A B A' B' : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : ∀ u, H (A • u) = A' • H u)
    (hB : ∀ u, H (B • u) = B' • H u)
    (he : realSLMobius A = realSLMobius B) : realSLMobius A' = realSLMobius B' := by
  apply realSLMobius_ext_action
  intro y
  obtain ⟨u, rfl⟩ := H.surjective y
  rw [← hA, ← hB]
  apply congrArg H
  apply halfPlaneBoundaryPoint_injective
  exact (realSLMobius_action A u).symm.trans
    ((congrArg (fun f : complexMobiusGroup => f.val (halfPlaneBoundaryPoint u)) he).trans
      (realSLMobius_action B u))

/-- A genuine injective intertwiner preserves nontriviality of the same
projective action. -/
theorem original_SL_intertwiner_nontrivial
    (H : ℍ ≃ₜ ℍ) (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (hH : ∀ u, H (A • u) = B • H u) :
    realSLMobius B ≠ 1 := by
  intro hB
  apply hA
  have hact (u : ℍ) : A • u = u := by
    apply H.injective
    rw [hH]
    apply halfPlaneBoundaryPoint_injective
    exact (realSLMobius_action B (H u)).symm.trans (by rw [hB]; rfl)
  simpa only [map_one] using realSLMobius_ext_action A 1 (fun u => by
    simpa only [one_smul] using hact u)

/-- A source conjugacy, with its possible inverse orientation, persists
for the same target word actions under a SINGLE actual covering lift. -/
theorem original_SL_intertwiner_projective_conjugacy
    (H : ℍ ≃ₜ ℍ) (A B C A' B' C' : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : ∀ u, H (A • u) = A' • H u)
    (hB : ∀ u, H (B • u) = B' • H u)
    (hC : ∀ u, H (C • u) = C' • H u)
    (he : realSLMobius (C * A * C⁻¹) = realSLMobius B ∨
      realSLMobius (C * A * C⁻¹) = realSLMobius B⁻¹) :
    realSLMobius (C' * A' * C'⁻¹) = realSLMobius B' ∨
      realSLMobius (C' * A' * C'⁻¹) = realSLMobius B'⁻¹ := by
  have hcac := original_SL_intertwiner_mul H (C * A) C⁻¹ (C' * A') C'⁻¹
    (original_SL_intertwiner_mul H C A C' A' hC hA) (original_SL_intertwiner_inv H C C' hC)
  rcases he with he | he
  · exact Or.inl (original_SL_intertwiner_projective_eq H _ B _ B' hcac hB he)
  · exact Or.inr (original_SL_intertwiner_projective_eq H _ B⁻¹ _ B'⁻¹ hcac
      (original_SL_intertwiner_inv H B B' hB) he)

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}

/-- The ENTIRE original deck group admits fixed global source words that
intertwine one marking-compatible whole covering lift on each target.
The half-plane and whole-disc coordinates, with their common square, are
retained simultaneously. -/
theorem exists_fixed_all_original_deck_words
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (hΓ : ∀ A, A ∈ Γ ↔ ∀ u, M.halfPlaneCover (A • u) = M.halfPlaneCover u) :
    ∃ W : Γ → FreeGroup (StandardLabels g),
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (E : X ≃ₜ m.carrier),
        ContinuousMap.Homotopic (ContinuousMap.ofClass E) m.markingMap →
        ∃ (H : ℍ ≃ₜ ℍ) (F : extendedUnitDisc ≃ₜ extendedUnitDisc),
          (∀ u, P.model.halfPlaneCover (H u) = E (M.halfPlaneCover u)) ∧
          (∀ u, P.model.discCover (F u) = E (M.discCover u)) ∧
          (∀ u, F (originalSLDiscCoordinate u) = originalSLDiscCoordinate (H u)) ∧
          ∀ (A : Γ),
            let B := FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) (W A)
            (∀ u, H (A.val • u) = B • H u) ∧
              ∀ u, F (originalSLDiscHomeomorph A.val u) = originalSLDiscHomeomorph B (F u) := by
  obtain ⟨W, hW⟩ := exists_fixed_original_peripheral_word_family (hg := hg) (e := e)
    M (fun A : Γ => A.val) (fun A => (hΓ A.val).mp A.property)
  refine ⟨W, ?_⟩
  intro m P E hE
  obtain ⟨H, hH, hword⟩ := hW m P E hE
  let C := originalSLDiscCoordinate
  let F : extendedUnitDisc ≃ₜ extendedUnitDisc := C.symm.trans (H.trans C)
  have hFC (u : ℍ) : F (C u) = C (H u) := by
    change C (H (C.symm (C u))) = C (H u)
    rw [C.symm_apply_apply]
  have hF (u : extendedUnitDisc) : P.model.discCover (F u) = E (M.discCover u) := by
    obtain ⟨v, rfl⟩ := C.surjective u
    rw [hFC]
    exact hH v
  refine ⟨H, F, hH, hF, hFC, ?_⟩
  intro A
  refine ⟨hword A, ?_⟩
  intro u
  obtain ⟨v, rfl⟩ := C.surjective u
  rw [originalSLDiscHomeomorph_coordinate, hFC, hFC, hword,
    originalSLDiscHomeomorph_coordinate]

end LowDimensionalTopology.Geometry.Teichmuller
