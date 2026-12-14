module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalBoundaryIntervals
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.ThreePeripheralMatrices
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularMirrorCommonPerpendiculars
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Reflection.FordNormalizedReflections

/-! The three original annular words preserve actual maximal ordinary intervals
in the unchanged original Cayley disc group. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped OnePoint UpperHalfPlane Pointwise

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius Fuchsian DiscreteGroups DiscreteGroups.Action.Actions

theorem annularPeripheralMatrix_global_reflection_product (E r x : ℝ)
    (hE : 0 < E) (hr : 0 < r) (i : Fin 3) :
    let S := annularPairReflectionMirrors E r x hE hr
    (realSLMobius (annularPeripheralMatrix E r x hE hr i)).val =
      (S (annularBoundaryGapRightMirror i)).globalReflection.val *
        (S (annularBoundaryGapLeftMirror i)).globalReflection.val := by
  have hprod (L M : HalfPlaneLine) :
      (realSLMobius (reflectionProductSL L M)).val =
        L.globalReflection.val * M.globalReflection.val :=
    realSL_reflection_factor_global (reflectionProductSL L M) M L
      (funext (reflectionProductSL_action L M))
  fin_cases i
  · exact hprod (HalfPlaneLine.circle 0 1 zero_lt_one) (HalfPlaneLine.circle 0 E hE)
  · exact hprod (HalfPlaneLine.circle x r hr) (HalfPlaneLine.circle 0 1 zero_lt_one)
  · exact hprod (HalfPlaneLine.circle 0 E hE) (HalfPlaneLine.circle x r hr)

/-- The strict original parameters make all three literal matrix words hyperbolic. -/
theorem annularPeripheralMatrix_hyperbolic (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) :
    MobiusHyperbolic (realSLMobius (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i)) := by
  have hprod (L M : HalfPlaneLine) (hd : L.HDisjoint M) :
      MobiusHyperbolic (realSLMobius (reflectionProductSL L M)) :=
    realSL_disjoint_reflections_hyperbolic (reflectionProductSL L M)
      (reflectionProductSL_nonidentity L M hd.1) M L
      ⟨hd.1.symm, hd.2.1.symm, hd.2.2.symm⟩
      (funext (reflectionProductSL_action L M))
  obtain ⟨h01, h02, h12⟩ := annularPairReflectionMirrors_hDisjoint E r x hE hr hin hout
  fin_cases i
  · exact hprod _ _ h01
  · exact hprod _ _ ⟨h02.1.symm, h02.2.1.symm, h02.2.2.symm⟩
  · exact hprod _ _ h12

/-- The whole original boundary word preserves the previously proved maximal component. -/
theorem annularPeripheralMatrix_preserves_originalBoundaryInterval (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) :
    (realSLMobius (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i)).val ''
      annularOriginalBoundaryInterval E r x hE hr hin hout i =
        annularOriginalBoundaryInterval E r x hE hr hin hout i := by
  obtain ⟨hleft, hright⟩ :=
    annularOriginalBoundaryInterval_adjacent_mirrors_preserve E r x hE hr hin hout i
  rw [annularPeripheralMatrix_global_reflection_product]
  change (fun z =>
    (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
      (annularBoundaryGapRightMirror i)).globalReflectionHomeomorph
      ((annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
        (annularBoundaryGapLeftMirror i)).globalReflectionHomeomorph z)) '' _ = _
  rw [← image_image, hleft, hright]

/-- The original half-plane maximal interval in the original Cayley coordinate. -/
def annularOriginalDiscBoundaryInterval (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
    (hin : 1 + r < x) (hout : x + r < E) (i : Fin 3) : Set ExtendedComplex :=
  cayleyMobius.val '' annularOriginalBoundaryInterval E r x hE hr hin hout i

theorem annularOriginalDiscBoundaryInterval_isInterval (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) :
    let P := annularPairReflectionHalfPlaneData E r x hE hr hin hout
    IsFuchsianIntervalOfDiscontinuity P.cayleyData.asFuchsianDisc
      (annularOriginalDiscBoundaryInterval E r x hE hr hin hout i) := by
  let G := annularPairReflectionGroup E r x (zero_lt_one.trans hE) hr
  let F := nativeConformalSubgroupMobiusHom G
    (annularPairReflectionGroup_le_conformal E r x (zero_lt_one.trans hE) hr)
  let P := annularPairReflectionHalfPlaneData E r x hE hr hin hout
  let e := mobiusBoundaryHomeomorph cayleyMobius
  let σ := subgroupConjugateEquivalence cayleyMobius F.range
  have he (g : F.range) (z : ExtendedComplex) : e (g • z) = σ g • e z := by
    change cayleyMobius • (g.val • z) =
      (cayleyMobius * g.val * cayleyMobius⁻¹) • (cayleyMobius • z)
    simp only [mul_smul, inv_smul_smul]
  have hcarrier : e '' P.asFuchsianDisc.carrier = P.cayleyData.asFuchsianDisc.carrier :=
    cayleyMobius_image_openHalfPlane
  exact (annularOriginalBoundaryInterval_isInterval E r x hE hr hin hout i).image_of_equivariant
    (annularPair_originalHalfPlane_nonElementary E r x hE hr hin)
    (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin) e σ.toEquiv he hcarrier

/-- The same indexed literal original disc word preserves the same actual interval. -/
theorem annularDiscPeripheralWord_preserves_originalBoundaryInterval (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) :
    (annularDiscPeripheralWord E r x hE hr hin hout i).val.val ''
      annularOriginalDiscBoundaryInterval E r x hE hr hin hout i =
        annularOriginalDiscBoundaryInterval E r x hE hr hin hout i := by
  rw [← annularPeripheralMatrix_disc E r x hE hr hin hout i]
  exact (stableAxis_conjugate_image cayleyMobius
    (realSLMobius (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i))
    (annularOriginalBoundaryInterval E r x hE hr hin hout i)).trans
      (congrArg (cayleyMobius.val '' ·)
        (annularPeripheralMatrix_preserves_originalBoundaryInterval E r x hE hr hin hout i))

/-- The entire boundary-word clause of AnnularPairBoundaryRecognition,
with the same original group, ordinary set, maximal intervals, and labels. -/
theorem annularDiscPeripheralWords_boundaryHyperbolic (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E) :
    let P := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
    ∀ i : Fin 3, IsBoundaryHyperbolic P.asFuchsianDisc
      (annularDiscPeripheralWord E r x hE hr hin hout i) := by
  let P := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
  change ∀ i : Fin 3, IsBoundaryHyperbolic P.asFuchsianDisc
    (annularDiscPeripheralWord E r x hE hr hin hout i)
  intro i
  exact ⟨annularDiscPeripheralWord_hyperbolic E r x hE hr hin hout i
      (annularPeripheralMatrix_hyperbolic E r x hE hr hin hout i),
    annularOriginalDiscBoundaryInterval E r x hE hr hin hout i,
    annularOriginalDiscBoundaryInterval_isInterval E r x hE hr hin hout i,
    annularDiscPeripheralWord_preserves_originalBoundaryInterval E r x hE hr hin hout i⟩

/-- The original three boundary cyclic classes are now actual, without
assuming the boundary-recognition clause as an extra geometric certificate. -/
def annularOriginalBoundaryWordClass (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
    (hin : 1 + r < x) (hout : x + r < E) :=
  annularBoundaryWordClass E r x hE hr hin hout
    (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)

theorem annularOriginalBoundaryWordClass_injective (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E) :
    Function.Injective (annularOriginalBoundaryWordClass E r x hE hr hin hout) :=
  annularBoundaryWordClass_injective E r x hE hr hin hout
    (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)

end LowDimensionalTopology.Geometry.Hyperbolic
