/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeneratorPrescribedRealization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMarkedSixModels
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalNormalizedCanonicalSystems
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalOrientedFrickeCoordinates

/-! Prescribed ordered generators, normalized group and the original marked
model comparisons with the geometric hypotheses proved. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation


variable {g : ℕ} (hg : 1 < g)

/-- The marked surface itself provides the reference and its ordered
loops. The normalized projective group is included in the unique data. -/
theorem existsUnique_originalNormalizedCanonicalSystem_proved (N : OriginalGeneratorMarkedSurface g) :
    ∃! s : OriginalCanonicalSystemData g, IsOriginalNormalizedCanonicalSystem hg N s := by
  obtain ⟨E, hE⟩ := N.exists_canonical_cut hg
  exact existsUnique_originalNormalizedCanonicalSystem hg N E hE
    (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg E)
    (originalGeneratorPrescribedPositiveSmoothRealization_proved hg N) N

/-- The entire normalized system is unchanged under geometric equivalence. -/
theorem originalNormalizedCanonicalSystem_eq_of_equivalent_proved
    {M N : OriginalGeneratorMarkedSurface g} (hMN : M.Equivalent N)
    {s t : OriginalCanonicalSystemData g}
    (hs : IsOriginalNormalizedCanonicalSystem hg M s)
    (ht : IsOriginalNormalizedCanonicalSystem hg N t) : s = t := by
  obtain ⟨E, hE⟩ := M.exists_canonical_cut hg
  exact originalNormalizedCanonicalSystem_eq_of_equivalent hg M E hE
    (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg E)
    (originalGeneratorPrescribedPositiveSmoothRealization_proved hg M)
    (originalCanonicalCutQCPositiveTransport M.surface hg M.point E) hMN hs ht

variable (B : OriginalGeneratorMarkedSurface g)
    (D : OriginalOrientedCanonicalCut B.surface g (lt_trans Nat.zero_lt_one hg) B.point)
    (hD : D.family = B.classes)

local notation "hA" => canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D
local notation "hAlt" =>
  (fun m => NormalizedCanonicalFuchsianModel.canonicalLastPairAxisAlternation (chosenCanonicalModel (hA) m))
local notation "hGeom" => originalCanonicalCutQCPositiveTransport B.surface hg B.point D
local notation "hRealize" => originalGeneratorPrescribedPositiveSmoothRealization_proved hg B

/-- The original quasiconformal marking quotient maps bijectively to
the ordered-generator quotient. -/
theorem originalQCGeneratorComparison_bijective_proved :
    Function.Bijective (originalQCGeneratorComparison hg B D hD (hGeom)) :=
  originalQCGeneratorComparison_bijective hg B D hD (hGeom) (hRealize)

/-- The actual marked generator coordinates are precisely the displayed
matrix coordinates in every model of the same marked surface. -/
theorem originalCanonicalFrickeCoordinates_mk_eq_model_proved
    (N : OriginalGeneratorMarkedSurface g)
    (E : OriginalOrientedCanonicalCut N.surface g (lt_trans Nat.zero_lt_one hg) N.point)
    (hE : E.family = N.classes)
    (P : NormalizedCanonicalFuchsianModel hg E.polygon (MarkedRiemannSurface.refl N.surface)) :
    originalCanonicalFrickeCoordinates hg B D hD (hGeom) (hRealize) (hA)
        (OriginalGeneratorTeichmullerSpace.mk N) =
      flattenFirstBookData P.firstBookCoordinates :=
  originalCanonicalFrickeCoordinates_mk_eq_model hg B D hD (hGeom) (hRealize) (hA) N E hE P

/-- The smooth marking comparison has the same coordinate vector. -/
theorem originalCanonicalFrickeCoordinates_comparison_proved
    (t : TeichmullerSpace.{0, 0} B.surface) :
    originalCanonicalFrickeCoordinates hg B D hD (hGeom) (hRealize) (hA)
        (originalGeneratorComparison hg B (originalCanonicalFamilyMarkingTransport_proved hg B) t) =
      finiteFrickeCoordinates (hA) t :=
  originalCanonicalFrickeCoordinates_comparison hg B D hD (hGeom) (hRealize) (hA) t

/-- Bijectivity onto the original intrinsic Fricke locus. -/
theorem originalCanonicalFrickeMap_bijective_proved :
    Function.Bijective (originalCanonicalFrickeMap hg B D hD (hGeom) (hRealize) (hA)) :=
  originalCanonicalFrickeMap_bijective hg B D hD (hGeom) (hRealize) (hA) (hAlt)

/-- The actual composite from quasiconformal markings is bijective. -/
theorem originalCanonicalFrickeMap_comp_qc_bijective_proved :
    Function.Bijective
      (originalCanonicalFrickeMap hg B D hD (hGeom) (hRealize) (hA) ∘
        originalQCGeneratorComparison hg B D hD (hGeom)) :=
  (originalCanonicalFrickeMap_bijective_proved hg B D hD).comp
    (originalQCGeneratorComparison_bijective_proved hg B D hD)

include hD in
/-- The intrinsic Fricke locus is precisely the native image. -/
theorem originalCanonicalFrickeImage_eq_nativeFrickeImage_proved :
    originalCanonicalFrickeImage hg = nativeFrickeImage (hA) :=
  originalCanonicalFrickeImage_eq_nativeFrickeImage hg B D hD (hGeom) (hRealize) (hA)

/-- For the given reference and any cut realizing its ordered family,
all the original comparisons are homeomorphisms with their actual maps. -/
theorem original_marked_six_models_homeomorphic_proved :
    let mQ : PseudoMetricSpace (GeneralQC.ClosedSpace B.surface) :=
      GeneralQC.pseudoMetricSpace
        (GeneralQC.Surface.ofRiemannSurface B.surface.toRiemannSurface)
    letI : TopologicalSpace (GeneralQC.ClosedSpace B.surface) :=
      mQ.toUniformSpace.toTopologicalSpace
    let mT : MetricSpace (TeichmullerSpace.{0, 0} B.surface) :=
      TeichmullerSpace.qcMetricSpace B.surface hg B.genus
    letI : TopologicalSpace (TeichmullerSpace.{0, 0} B.surface) :=
      mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace (OriginalGeneratorTeichmullerSpace g) :=
      TopologicalSpace.induced
        (originalCanonicalFrickeCoordinates hg B D hD (hGeom) (hRealize) (hA)) inferInstance
    let I :=
      (GeneralQC.closedSourceEquiv B.surface).trans
        (TeichmullerSpace.qcEquiv B.surface hg B.genus).symm
    let C := originalGeneratorComparison hg B
      (originalCanonicalFamilyMarkingTransport_of_qcCutPositiveTransport hg B D hD (hGeom))
    let Phi := originalQCGeneratorComparison hg B D hD (hGeom)
    let F := originalCanonicalFrickeMap hg B D hD (hGeom) (hRealize) (hA)
    ∃ (Hqn : GeneralQC.ClosedSpace B.surface ≃ₜ TeichmullerSpace.{0, 0} B.surface)
      (Hno : TeichmullerSpace.{0, 0} B.surface ≃ₜ OriginalGeneratorTeichmullerSpace g)
      (Hof : OriginalGeneratorTeichmullerSpace g ≃ₜ originalCanonicalFrickeImage hg),
      (∀ z, Hqn z = I z) ∧
      (∀ t, Hno t = C t) ∧
      (∀ q, Hof q = F q) ∧
      (∀ z, Hno (Hqn z) = Phi z) ∧
      Nonempty (originalCanonicalFrickeImage hg ≃ₜ (Fin (6 * g - 6) → ℝ)) :=
  original_marked_six_models_homeomorphic hg B D hD (hGeom) (hRealize) (hA) (hAlt)


end LowDimensionalTopology.Geometry.Teichmuller
