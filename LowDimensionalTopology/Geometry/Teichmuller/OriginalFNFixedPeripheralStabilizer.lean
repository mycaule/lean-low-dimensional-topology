/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedPeripheralWordFamily
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPantsDeckEquiv
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel

/-!
# Fixed peripheral words form the actual target pants stabilizer basis

Start with a genuine free basis of one exact reference component stabilizer
and actual source matrix representatives.  Two fixed global source words
then represent the transported basis of every actual target component,
through one marking-compatible covering lift.  In particular, no unrelated
target pants basis is selected when the canonical Fricke matrices vary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius DiscreteGroups

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}

/-- A genuine source peripheral free basis has two fixed canonical words
representing the SAME transported free basis of every exact target pants
stabilizer.  The original and target component projections and the single
whole-disc covering homeomorphism are retained in the conclusion. -/
theorem exists_fixed_original_peripheral_stabilizer_basis
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (P₀ : Set X)
    (z : M.discCover ⁻¹' P₀)
    (b : FreeGroupBasis (Fin 2) (pantsNielsenStabilizer M P₀ z))
    (A : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : ∀ i, discCayleyMobius (A i) = (b i).val) :
    ∃ W : Fin 2 → FreeGroup (StandardLabels g),
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (f : X ≃ₜ m.carrier),
        ContinuousMap.Homotopic (ContinuousMap.ofClass f) m.markingMap →
        ∀ (Q : Set m.carrier), f '' P₀ = Q →
        ∃ (w : P.model.discCover ⁻¹' Q) (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
          (ρ : pantsNielsenStabilizer M P₀ z ≃* pantsNielsenStabilizer P.model Q w),
          w.val = F z.val ∧
          (∀ u, P.model.discCover (F u) = f (M.discCover u)) ∧
          F '' connectedComponentIn (M.discCover ⁻¹' P₀) z.val =
            connectedComponentIn (P.model.discCover ⁻¹' Q) w.val ∧
          ∀ i, discCayleyMobius
            (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) (W i)) =
              (ρ (b i)).val ∧
            ∀ u, F (originalSLDiscHomeomorph (A i) u) =
              originalSLDiscHomeomorph
                (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) (W i))
                (F u) := by
  have hdeck (i : Fin 2) (u : ℍ) :
      M.halfPlaneCover (A i • u) = M.halfPlaneCover u := by
    apply (M.cayley_conjugate_mem_group_iff_deck (A i)).mp
    change discCayleyMobius (A i) ∈ M.group
    rw [hA]
    exact (b i).property.1
  obtain ⟨W, hW⟩ := exists_fixed_original_peripheral_word_family (hg := hg) (e := e) M A hdeck
  refine ⟨W, ?_⟩
  intro m P f hhom Q hPQ
  obtain ⟨H, hH, hword⟩ := hW m P f hhom
  let C := originalSLDiscCoordinate
  let F : extendedUnitDisc ≃ₜ extendedUnitDisc := C.symm.trans (H.trans C)
  have hFC (u : ℍ) : F (C u) = C (H u) := by
    change C (H (C.symm (C u))) = C (H u)
    rw [C.symm_apply_apply]
  have hF (u : extendedUnitDisc) : P.model.discCover (F u) = f (M.discCover u) := by
    obtain ⟨v, rfl⟩ := C.surjective u
    rw [hFC]
    exact hH v
  have hmem (x : X) : f x ∈ Q ↔ x ∈ P₀ := by
    rw [← hPQ]
    exact f.injective.mem_set_image
  let w : P.model.discCover ⁻¹' Q := ⟨F z.val, by
    change P.model.discCover (F z.val) ∈ Q
    rw [hF]
    exact (hmem _).mpr z.property⟩
  have hpre : F '' (M.discCover ⁻¹' P₀) = P.model.discCover ⁻¹' Q := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      change P.model.discCover (F v) ∈ Q
      rw [hF]
      exact (hmem _).mpr hv
    · intro hu
      refine ⟨F.symm u, ?_, F.apply_symm_apply u⟩
      apply (hmem _).mp
      rw [← hF, F.apply_symm_apply]
      exact hu
  have hcomp : F '' connectedComponentIn (M.discCover ⁻¹' P₀) z.val =
      connectedComponentIn (P.model.discCover ⁻¹' Q) w.val := by
    rw [F.image_connectedComponentIn z.property, hpre]
  let : MulAction (pantsNielsenStabilizer M P₀ z) extendedUnitDisc :=
    mobiusDomainAction (pantsNielsenExtensionDomain M P₀ z)
  let : MulAction (pantsNielsenStabilizer P.model Q w) extendedUnitDisc :=
    mobiusDomainAction (pantsNielsenExtensionDomain P.model Q w)
  obtain ⟨ρ, hρ⟩ := exists_originalFNPantsDeckEquiv M P.model P₀ Q z w f F hF hcomp
  refine ⟨w, F, ρ, rfl, hF, hcomp, ?_⟩
  intro i
  let S := FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) (W i)
  have hS : discCayleyMobius S ∈ P.model.group :=
    P.model.cayley_conjugate_mem_group_of_deck S (canonicalWord_preserves_halfPlaneCover P (W i))
  let D := unitDiscMobiusInvariantDomain P.model.group P.model.invariant
  let : MulAction P.model.group extendedUnitDisc := mobiusDomainAction D
  let : IsCancelSMul P.model.group extendedUnitDisc :=
    mobius_discontinuous_noElliptic_isCancelSMul P.model.group
      ((isMobiusDiscontinuousOn_iff_subtype P.model.group extendedUnitDisc P.model.invariant).mp
        P.model.discontinuous) P.model.no_elliptic
  let c : P.model.group := ⟨(ρ (b i)).val, (ρ (b i)).property.1⟩
  let d : P.model.group := ⟨discCayleyMobius S, hS⟩
  have hsource (u : extendedUnitDisc) : b i • u = originalSLDiscHomeomorph (A i) u := by
    apply Subtype.ext
    rw [originalSLDiscHomeomorph_coe, hA]
    rfl
  have htarget (u : extendedUnitDisc) : d • u = originalSLDiscHomeomorph S u := by
    apply Subtype.ext
    rw [originalSLDiscHomeomorph_coe]
    rfl
  have hnative (u : extendedUnitDisc) : F (b i • u) = d • F u := by
    obtain ⟨v, rfl⟩ := C.surjective u
    rw [hsource, originalSLDiscHomeomorph_coordinate, hFC, hFC, htarget,
      originalSLDiscHomeomorph_coordinate, hword]
  let u : extendedUnitDisc := discFiniteHomeomorph.symm 0
  have he : c • F u = d • F u := (hρ (b i) u).symm.trans (hnative u)
  have hcd : c = d := IsCancelSMul.right_cancel c d (F u) he
  refine ⟨(congrArg (fun a : P.model.group => a.val) hcd).symm, ?_⟩
  intro v
  rw [← hsource, hnative, htarget]

end LowDimensionalTopology.Geometry.Teichmuller
