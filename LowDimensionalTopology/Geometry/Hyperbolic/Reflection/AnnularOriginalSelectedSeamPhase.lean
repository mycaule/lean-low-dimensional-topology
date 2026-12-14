/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalShortestSeamFeet
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTracePhase

/-! Arbitrary given simple original cuff clocks retain the half-period
condition through the actual same-trace BV phase theorem. Two independently
selected globally shortest original seams may end at different other cuffs;
their actual starting-foot phase has square one. Coincident feet are allowed. -/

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
local notation "C" => threeBoundaryOpenCore D hNE
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout

/-- On ANY given simple original cuff parametrization, two actual points
fixed by the original annular reflection have a BV displacement equal to an integer multiple of the half-period. -/
theorem annularOriginalCuff_fixed_feet_phase_sq_eq_one
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain))
    (hcomp : ∃ a ∈ frontier C, connectedComponentIn (frontier C) a = range q.curve)
    (a b : range q.curve) (ha : J a.val = a.val) (hb : J b.val = b.val) :
    originalCuffTwistPhase q hq a b ^ 2 = 1 := by
  obtain ⟨r, hr, _hcov, _hinj, hall, c₀, c₁, hfeet⟩ :=
    annularPair_original_cuff_exact_fixed_points E r x hE hr hin hout
  obtain ⟨i, hi⟩ : range q.curve ∈ range (fun i => range (r i).curve) := by
    rw [hall]
    exact hcomp
  let a' := originalCuffSameTraceFoot q (r i) hi.symm a
  let b' := originalCuffSameTraceFoot q (r i) hi.symm b
  have ha' := ((hfeet i).2.2.2.1 a').mp ha
  have hb' := ((hfeet i).2.2.2.1 b').mp hb
  have hphase : originalCuffTwistPhase (r i) (hr i) a' b' ^ 2 = 1 := by
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · rw [ha', hb', originalCuffTwistPhase_self]
      simp
    · rw [ha', hb', (hfeet i).2.2.1]
      simp
    · rw [ha', hb', originalCuffTwistPhase_reverse, (hfeet i).2.2.1]
      simp
    · rw [ha', hb', originalCuffTwistPhase_self]
      simp
  apply (q.phase_sq_eq_one_iff_of_simple_trace_eq (r i) hq (hr i) hi.symm a b).mpr
  exact hphase

/-- Two independently selected globally shortest original seams starting
on the SAME given original cuff have a starting-foot difference that is an integer multiple of the half-period.
Their other target cuffs may differ, and neither given curve is changed. -/
theorem annularOriginal_shortest_seam_feet_phase_sq_eq_one
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain))
    (hcomp : ∃ a ∈ frontier C, connectedComponentIn (frontier C) a = range q.curve)
    (B T : Set (MobiusDomainQuotient (D).domain))
    (hB : ∃ b ∈ frontier C, connectedComponentIn (frontier C) b = B)
    (hT : ∃ t ∈ frontier C, connectedComponentIn (frontier C) t = T)
    (hAB : range q.curve ≠ B) (hAT : range q.curve ≠ T)
    (p d : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D))
    (hp₀ : p.curve 0 ∈ range q.curve) (hp₁ : p.curve 1 ∈ B)
    (hr₀ : d.curve 0 ∈ range q.curve) (hr₁ : d.curve 1 ∈ T)
    (hminp : ∀ s : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range s.curve ⊆ closure C → s.curve 0 ∈ range q.curve → s.curve 1 ∈ B →
        (M).rectifiableCurveLength p ≤ (M).rectifiableCurveLength s)
    (hminr : ∀ s : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range s.curve ⊆ closure C → s.curve 0 ∈ range q.curve → s.curve 1 ∈ T →
        (M).rectifiableCurveLength d ≤ (M).rectifiableCurveLength s) :
    originalCuffTwistPhase q hq ⟨p.curve 0, hp₀⟩ ⟨d.curve 0, hr₀⟩ ^ 2 = 1 := by
  obtain ⟨hpfix, _hpfixEnd⟩ := annularOriginal_shortest_seam_endpoints_fixed
    E r x hE hr hin hout (range q.curve) B hcomp hB hAB p hp₀ hp₁ hminp
  obtain ⟨hrfix, _hrfixEnd⟩ := annularOriginal_shortest_seam_endpoints_fixed
    E r x hE hr hin hout (range q.curve) T hcomp hT hAT d hr₀ hr₁ hminr
  exact annularOriginalCuff_fixed_feet_phase_sq_eq_one E r x hE hr hin hout
    q hq hcomp ⟨p.curve 0, hp₀⟩ ⟨d.curve 0, hr₀⟩ hpfix hrfix

end LowDimensionalTopology.Geometry.Hyperbolic
