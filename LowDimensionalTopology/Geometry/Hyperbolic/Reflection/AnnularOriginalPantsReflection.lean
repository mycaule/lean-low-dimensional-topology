/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses Wu Xiaobin's Li-Zhong-QC-formalization, fixed commit
1c0d5473c020b66ed5106331a38a61536760b9b2 (Apache-2.0), through its public
anticonformal-involution predicate; see THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalPantsExistence
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalReflectionSeams
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffIsometricTransport

/-! The same original annular quotient reflection is an isometry for its
actual hyperbolic model distance, preserves every individual original cuff
component, and has the complete original three-seam description. Actual
pointwise related original geodesics also have identical whole BV prefixes.
No assertion about arbitrary other pants or their own extensions is made. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout
local notation "R0" => halfPlaneLineReflectionIsometry
  (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 0)

theorem annularPairDiscQuotientReflection_halfPlaneCover (w : ℍ) :
    J ((M).halfPlaneCover w) = (M).halfPlaneCover (R0 w) := by
  rw [annularOriginal_halfPlaneCover_eq_cayleyProjection E r x hE hr hin hout w,
    annularPairDiscQuotientReflection_projection]
  exact (annularOriginal_halfPlaneCover_eq_cayleyProjection E r x hE hr hin hout (R0 w)).symm

theorem annularPairDiscQuotientReflection_distance (u v : MobiusDomainQuotient (D).domain) :
    (M).distance (J u) (J v) = (M).distance u v := by
  have hcover := annularPairDiscQuotientReflection_halfPlaneCover E r x hE hr hin hout
  have hle (a b : MobiusDomainQuotient (D).domain) :
      (M).distance (J a) (J b) ≤ (M).distance a b := by
    obtain ⟨w, rfl⟩ := (M).halfPlaneCover_surjective a
    obtain ⟨t, ht, hd⟩ := (M).exists_distance_realizing_halfPlane_lift w b
    calc
      (M).distance (J ((M).halfPlaneCover w)) (J b) =
          (M).distance ((M).halfPlaneCover (R0 w)) ((M).halfPlaneCover (R0 t)) := by
        rw [← ht, hcover, hcover]
      _ ≤ dist (R0 w) (R0 t) := (M).distance_halfPlaneCover_le _ _
      _ = dist w t := (R0).dist_eq _ _
      _ = (M).distance ((M).halfPlaneCover w) b := hd.symm
  apply le_antisymm (hle u v)
  have hh := hle (J u) (J v)
  rwa [annularPairDiscQuotientReflection_involutive E r x hE hr hin hout u,
    annularPairDiscQuotientReflection_involutive E r x hE hr hin hout v] at hh

theorem annularPairDiscQuotientReflection_isometry :
    let := (M).metricSpace
    Isometry J := by
  let := (M).metricSpace
  apply Isometry.of_dist_eq
  intro u v
  exact annularPairDiscQuotientReflection_distance E r x hE hr hin hout u v

theorem annularOriginalReflectedCuff_prefix_length
    (q s : OriginalClosedGeodesic M)
    (hcurve : ∀ t : ℝ, s.curve t = J (q.curve t)) (u : I) :
    (M).rectifiableCurveLength (originalCuffPrefixPiece s u) =
      (M).rectifiableCurveLength (originalCuffPrefixPiece q u) :=
  originalCuffPrefixPiece_length_of_covering_isometry q s J R0
    (fun w => (annularPairDiscQuotientReflection_halfPlaneCover E r x hE hr hin hout w).symm)
    hcurve u

theorem annularOriginalReflectedCuff_length
    (q s : OriginalClosedGeodesic M)
    (hcurve : ∀ t : ℝ, s.curve t = J (q.curve t)) : s.length = q.length := by
  rw [← originalCuffPrefixPiece_one_length s, ← originalCuffPrefixPiece_one_length q]
  exact annularOriginalReflectedCuff_prefix_length E r x hE hr hin hout q s hcurve 1


/-- Every original mirror gives the same actual reflected point on the same quotient. -/
theorem annularPairDiscQuotientReflection_halfPlaneCover_mirror (i : Fin 3) (w : ℍ) :
    J ((M).halfPlaneCover w) =
      (M).halfPlaneCover ((annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr i).reflection w) := by
  have hn := annularPairQuotientReflection_mirror_projection E r x (zero_lt_one.trans hE) hr i w
  rw [annularPairQuotientReflection_projection] at hn
  have he := congrArg (annularPairCayleyOrbitHomeomorph E r x hE hr hin hout) hn
  rw [annularPairCayleyOrbitHomeomorph_projection,
    annularPairCayleyOrbitHomeomorph_projection] at he
  exact (annularPairDiscQuotientReflection_halfPlaneCover E r x hE hr hin hout w).trans he

theorem annularOriginalMirror_perpendicular_trace_invariant
    (i : Fin 3) (N : HalfPlaneLine) (p : ℍ)
    (hp : (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr i).OrthogonalAt N p) :
    J '' ((M).halfPlaneCover '' N.carrier) = (M).halfPlaneCover '' N.carrier := by
  let L := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr i
  calc
    J '' ((M).halfPlaneCover '' N.carrier) =
        (M).halfPlaneCover '' (L.reflection '' N.carrier) := by
      rw [image_image, image_image]
      congr 1
      funext w
      exact annularPairDiscQuotientReflection_halfPlaneCover_mirror E r x hE hr hin hout i w
    _ = _ := by rw [L.reflection_image_of_orthogonalAt N p hp]

theorem annularPairDiscQuotientReflection_preserves_each_boundary_component
    (T : Set (MobiusDomainQuotient (D).domain))
    (hT : ∃ y ∈ frontier (threeBoundaryOpenCore D hNE),
      connectedComponentIn (frontier (threeBoundaryOpenCore D hNE)) y = T) : J '' T = T := by
  obtain ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13, h12, h21, h23, h32, h31, h13⟩ :=
    annularPairReflectionMirrors_exists_sixFeet E r x hE hr hin hout
  obtain ⟨q, _hq, _hinj, hall, ht12, ht31, ht23, _hfeet⟩ :=
    annularSixFeet_original_cuff_endpoints E r x hE hr hin hout
      (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
      (annularPair_originalNielsenSignature E r x hE hr hin hout)
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hrange : T ∈ range (fun i => range (q i).curve) := by rw [hall]; exact hT
  obtain ⟨i, rfl⟩ := hrange
  fin_cases i
  · change J '' range (q 0).curve = range (q 0).curve
    rw [ht12]
    exact annularOriginalMirror_perpendicular_trace_invariant E r x hE hr hin hout 0 K12 p12 h12
  · change J '' range (q 1).curve = range (q 1).curve
    rw [ht31]
    exact annularOriginalMirror_perpendicular_trace_invariant E r x hE hr hin hout 0 K31 p13 h13
  · change J '' range (q 2).curve = range (q 2).curve
    rw [ht23]
    exact annularOriginalMirror_perpendicular_trace_invariant E r x hE hr hin hout 1 K23 p23 h23

local notation "Roriginal" => threeBoundaryQuotientRiemannSurface D
local notation "C" => threeBoundaryOpenCore D hNE
local notation "Jopen" => annularPairDiscCoreReflection E r x hE hr hin hout
local notation "Jbar" => annularPairDiscClosedCoreReflection E r x hE hr hin hout

theorem annularPairOriginalReflectionSeams_unconditional :
    let Ac := (Roriginal).toRiemannAtlas.liftLocalHomeomorph
      (Subtype.val : C → MobiusDomainQuotient (D).domain)
      (isOpen_threeBoundaryOpenCore D hNE).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    letI := Ac.toChartedSpace
    ∃ (q : Fin 3 → OriginalClosedGeodesic M)
      (s t : Fin 3 → MobiusDomainQuotient (D).domain)
      (arc : ∀ i : Fin 3, Path (s i) (t i)),
      IsCompact (closure C) ∧
      LiZhongQC.IsAnticonformalInvolution Jopen ∧ orderOf Jopen = 2 ∧ orderOf Jbar = 2 ∧
      (∀ i : Fin 3, Function.Injective ((q i).periodic.lift :
        AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ z ∈ frontier C, connectedComponentIn (frontier C) z = T} ∧
      (∀ p : C, (Jbar ⟨p.val, subset_closure p.property⟩).val = (Jopen p).val) ∧
      Pairwise (fun i j : Fin 3 => Disjoint (range (arc i)) (range (arc j))) ∧
      (∀ i : Fin 3,
        IsOriginalGeodesicArc M (arc i) ∧ range (arc i) ⊆ closure C ∧
        (∀ a ∈ Ioo (0 : I) 1, arc i a ∈ C) ∧
        s i ∈ range (q i).curve ∧ t i ∈ range (q (i + 1)).curve ∧
        HasRegularOrthogonalInwardGerms Roriginal
          (range (arc i) ∩ C) (range (q i).curve) (s i) ∧
        HasRegularOrthogonalInwardGerms Roriginal
          (range (arc i) ∩ C) (range (q (i + 1)).curve) (t i)) ∧
      ((Subtype.val : closure C → MobiusDomainQuotient (D).domain) ''
        {p | Jbar p = p} = ⋃ i : Fin 3, range (arc i)) ∧
      (Subtype.val : C → MobiusDomainQuotient (D).domain) ''
        {p | Jopen p = p} = C ∩ ⋃ i : Fin 3, range (arc i)  := by
  exact annularPairOriginalReflectionSeams E r x hE hr hin hout
    (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
    (annularPair_originalNielsenSignature E r x hE hr hin hout)

end LowDimensionalTopology.Geometry.Hyperbolic
