module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalCoreArea
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.PrescribedOriginalPants

/-! The original prescribed-length pants theorem on the unchanged actual
annular quotient, now without boundary-recognition assumptions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces

/-- The same original annular group has genus-zero, three-boundary Nielsen
signature, with its actual non-elementarity and finite-generation witnesses. -/
theorem annularPair_originalNielsenSignature (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E) :
    HasNielsenFuchsianSignature
      (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
      (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin)
      (annularPairReflectionDiscGroup_fg E r x hE hr hin hout) 0 [] 0 3 :=
  annularPair_hasNielsenSignature_of_boundaryRecognition
    annularPairBoundaryRecognition E r x hE hr hin hout

/-- The original Nielsen kernel itself is a pants region in its own
original quotient, and its actual closed core is compact. -/
theorem annularPair_originalCore_isPants_and_compact (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E) :
    let P := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
    let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
    let hno := annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout
    IsHyperbolicPairOfPants (threeBoundaryQuotientModel P hno) (threeBoundaryOpenCore P hNE) ∧
      IsCompact (threeBoundaryClosedCore P hNE) :=
  annularPair_originalCore_isPants_and_closedCore_compact
    annularPairBoundaryRecognition E r x hE hr hin hout

/-- Arbitrary three positive lengths occur on the three actual original
boundary components of the same constructed pants, with the original full
periods, covering matrices, labels and frontier census retained. -/
theorem exists_prescribed_original_annular_pants_unconditional
    (a1 a2 a3 : ℝ) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) :
    ∃ E r x : ℝ, ∃ hE : 1 < E, ∃ hr : 0 < r,
      ∃ hin : 1 + r < x, ∃ hout : x + r < E,
      let P := HalfPlaneFuchsianGroup.cayleyData
        (annularPairReflectionHalfPlaneData E r x hE hr hin hout)
      let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
      let M := threeBoundaryQuotientModel P
        (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
      ∃ q : Fin 3 → OriginalClosedGeodesic M,
        IsHyperbolicPairOfPants M (threeBoundaryOpenCore P hNE) ∧
        IsCompact (threeBoundaryClosedCore P hNE) ∧
        (∀ i, LiZhongQC.Covers M.halfPlaneCover
            (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr (![0, 2, 1] i))
            (q i).toLoop ∧
          Function.Injective ((q i).periodic.lift :
            AddCircle (1 : ℝ) → MobiusDomainQuotient P.domain) ∧
          (q i).length = ENNReal.ofReal (![a1, a2, a3] i)) ∧
        Function.Injective (fun i => range (q i).curve) ∧
        range (fun i => range (q i).curve) =
          {T | ∃ z ∈ frontier (threeBoundaryOpenCore P hNE),
            connectedComponentIn (frontier (threeBoundaryOpenCore P hNE)) z = T} :=
  exists_prescribed_original_annular_pants annularPairBoundaryRecognition
    a1 a2 a3 ha1 ha2 ha3

end LowDimensionalTopology.Geometry.Hyperbolic
