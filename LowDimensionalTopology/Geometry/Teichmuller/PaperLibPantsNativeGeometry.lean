/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the project-local right-hexagon and pants-cover geometry of The
PaperLib contributors, google-deepmind/formal-papers commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibPantsFuchsianGroup
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.HorocyclicRegions
public import LowDimensionalTopology.Geometry.Hyperbolic.Area.NativeIsometryMeasure
public import LowDimensionalTopology.External.TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet

/-! The actual native lines, convexity and area of the standard pants
tiles in the project's original half-plane geometry. The octagon's area
bound follows from its two genuine right-angled hexagons.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller
open Hyperbolic Surfaces TauCeti.UpperHalfPlane

/-- The PaperLib whole unit-speed line is a genuine original native
h-line parametrization, with exactly the same parameter and carrier. -/
theorem paperLibNativeGeodesicLine_isHGeodesicParam (g : PSL(2, ℝ)) :
    IsHGeodesicParam (geodesicLine g) := by
  obtain ⟨L, hL⟩ := Hyperbolic.Isometry.halfPlane_image_hLine
    (isometry_smul ℍ g) (HalfPlaneLine.vertical 0)
  refine ⟨isometry_geodesicLine g, ?_⟩
  have hbase : (HalfPlaneLine.vertical 0).carrier = range (geodesicLine (1 : PSL(2, ℝ))) := by
    rw [range_geodesicLine_one]
    rfl
  have hrange : range (geodesicLine g) = L.carrier := by
    rw [hbase] at hL
    change g • range (geodesicLine 1) = L.carrier at hL
    simpa only [smul_range_geodesicLine, mul_one] using hL
  rw [hrange]
  exact L.isHLine

/-- Native oriented PSL half-planes have the project's actual hyperbolic
convexity, independently of any topological pants recognition. -/
theorem paperLibNativeLeftHalfPlane_hConvex (g : PSL(2, ℝ)) : HConvex (leftHalfPlane g) := by
  rw [leftHalfPlane_def]
  exact (hReCutLt_hConvex 0).isometry_image (isometry_smul ℍ g)

end LowDimensionalTopology.Geometry.Teichmuller

namespace TauCeti.UpperHalfPlane.PantsDecomposition
open LowDimensionalTopology.Geometry Hyperbolic Teichmuller

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type} [Fintype ι] [Nonempty ι]
  (P : PantsDecomposition Γ ι)

/-- The literal open lifted tile region has the original h-convexity. -/
theorem interior_pantsCover_hConvex [DiscreteTopology Γ] (p : ι) :
    HConvex (interior (P.pantsCover p)) := by
  rw [show interior (P.pantsCover p) =
      ⋂ idx : P.pantsSubgroup p × Fin 3,
        leftHalfPlane ((idx.1.val : PSL(2, ℝ)) * P.axis p idx.2) by
    ext z
    simp [P.interior_pantsCover_eq_iInter_leftHalfPlane p, smul_leftHalfPlane]]
  exact HConvex.iInter (fun _ => paperLibNativeLeftHalfPlane_hConvex _)

/-- The actual compact right-angled hexagonal tile has density area pi. -/
theorem volume_hex_carrier (p : ι) :
    volume (P.hex p).carrier = ENNReal.ofReal Real.pi := by
  rw [(P.hex p).volume_carrier]
  simp_rw [P.hex_def, interiorAngle_rightAngledHexagon]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- Both actual tiles, including the reflected copy, retain that same
original density area. -/
theorem volume_tileCarrier (p : ι) (b : Bool) :
    volume (P.tileCarrier p b) = ENNReal.ofReal Real.pi := by
  rw [P.tileCarrier_def]
  cases b
  · exact P.volume_hex_carrier p
  · change volume (geodesicReflection (P.seam p) '' (P.hex p).carrier) = _
    have hmeas : MeasurableSet (P.hex p).carrier := by
      have h := (P.isCompact_tileCarrier p false).isClosed.measurableSet
      simpa only [P.tileCarrier_def, Bool.false_eq_true, ↓reduceIte] using h
    have himage : geodesicReflection (P.seam p) '' (P.hex p).carrier =
        (geodesicReflection (P.seam p)).symm ⁻¹' (P.hex p).carrier :=
      (geodesicReflection (P.seam p)).toHomeomorph.toEquiv.image_eq_preimage_symm _
    rw [himage]
    rw [(nativeIsometry_measurePreserving (geodesicReflection (P.seam p)).symm).measure_preimage
      hmeas.nullMeasurableSet]
    exact P.volume_hex_carrier p

/-- The real compact octagon domain has actual density area at most two pi. -/
theorem volume_pantsOctagon_le (p : ι) :
    volume (P.pantsOctagon p) ≤ ENNReal.ofReal (2 * Real.pi) := by
  rw [P.pantsOctagon_def]
  calc
    volume (P.tileCarrier p false ∪ P.tileCarrier p true) ≤
        volume (P.tileCarrier p false) + volume (P.tileCarrier p true) := measure_union_le _ _
    _ = ENNReal.ofReal Real.pi + ENNReal.ofReal Real.pi := by rw [P.volume_tileCarrier, P.volume_tileCarrier]
    _ = ENNReal.ofReal (2 * Real.pi) := by
      rw [← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le]
      congr 1
      ring

end TauCeti.UpperHalfPlane.PantsDecomposition
