module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCanonicalTube
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleClosedGeodesic
public import LowDimensionalTopology.Geometry.Fuchsian.Collar.HyperbolicCollarSeparation

/-!
# Disjoint prescribed intrinsic collars

The actual single-traversal period supplies a simple covering element.
Canonical-region separation then applies to all translates of two disjoint
original traces, and the full intrinsic tube identity descends that separation
to the original surface. No finiteness restriction is imposed on a family.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius DiscreteGroups Fuchsian

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R}

/-- Disjoint actual simple closed geodesics have disjoint whole intrinsic
tubes at the prescribed collar half-widths. -/
theorem OriginalClosedGeodesic.disjoint_tubularNeighborhood_collarHalfWidth
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (hdisj : Disjoint (Set.range q.curve) (Set.range r.curve)) :
    Disjoint (q.tubularNeighborhood (collarHalfWidth q.length.toReal))
      (r.tubularNeighborhood (collarHalfWidth r.length.toReal)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, htA, hAΓ, hcovA, hsA, _hgenA⟩ :=
    q.exists_simple_axis_of_circle_injective hp hq
  obtain ⟨B, hB, htB, hBΓ, hcovB, hsB, _hgenB⟩ :=
    r.exists_simple_axis_of_circle_injective hp hr
  let P := sourceHalfPlaneFuchsianGroup (LiZhongQC.utm_x2_isFuchsian hp)
  have hG : IsEllipticFree (Γ.map realSLMobius) := by
    intro f hf
    obtain ⟨E, hEΓ, hEf⟩ := Subgroup.mem_map.mp f.property
    have hEll : MobiusElliptic (realSLMobius E) := by
      rw [hEf]
      exact hf
    have htr := (realSLMobius_elliptic_iff E hEll.1).mp hEll
    have hsmall : |E 0 0 + E 1 1| < 2 := by
      apply abs_lt_of_sq_lt_sq ?_ (by norm_num)
      simpa only [Matrix.trace_fin_two, show (2 : ℝ) ^ 2 = 4 by norm_num] using htr
    obtain ⟨τ, hτ⟩ := LiZhongQC.s27g_elliptic_fixed hsmall
    rcases LiZhongQC.s27g_actsFreely hp E hEΓ τ hτ with he | he
    · rw [he] at htr
      norm_num [Matrix.trace_fin_two] at htr
    · rw [he] at htr
      norm_num [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_fin_two] at htr
  rw [q.tubularNeighborhood_collarHalfWidth_eq_canonical_image hp A hAΓ htA hcovA,
    r.tubularNeighborhood_collarHalfWidth_eq_canonical_image hp B hBΓ htB hcovB]
  apply Set.disjoint_left.mpr
  rintro x ⟨z, hz, hzx⟩ ⟨w, hw, hwx⟩
  obtain ⟨C, hCΓ, hCz⟩ := (hp.2.2.2 z w).mp (hzx.trans hwx.symm)
  have hCH : realSLMobius C ∈ Γ.map realSLMobius :=
    Subgroup.mem_map.mpr ⟨C, hCΓ, rfl⟩
  let D := C * A * C⁻¹
  have hsD : IsSimple (Γ.map realSLMobius) (realSLMobius D) := by
    dsimp only [D]
    simp only [map_mul, map_inv]
    have hc := hsA.conjugate (realSLMobius C)
    have hK : DiscreteGroups.Action.Actions.subgroupConjugate (realSLMobius C)
        (Γ.map realSLMobius) = Γ.map realSLMobius :=
      (Subgroup.mem_normalizer_iff_map_conj_eq).mp ((Γ.map realSLMobius).le_normalizer hCH)
    rwa [hK] at hc
  let hD := hsD.2.1.1.1
  let htD := (realSLMobius_hyperbolic_iff D hD).mp hsD.2.1
  have haxisD : (hHyperbolicAxis D hD htD).carrier =
      (fun u : ℍ => C • u) '' (hHyperbolicAxis A hA htA).carrier := by
    dsimp only [D]
    rw [hHyperbolicAxis_conjugation A C hA htA, HalfPlaneLine.realGLMap_carrier]
    rfl
  have hno : Disjoint (hHyperbolicAxis D hD htD).carrier
      (hHyperbolicAxis B hB htB).carrier := by
    apply Set.disjoint_left.mpr
    intro u huD huB
    rw [haxisD] at huD
    obtain ⟨v, hv, rfl⟩ := huD
    have hqmem : M.halfPlaneCover (C • v) ∈ Set.range q.curve := by
      rw [LiZhongQC.s30a_p_smul hp hCΓ,
        q.trace_eq_axis_image_of_covers hp A hAΓ hA htA hcovA]
      exact ⟨v, hv, rfl⟩
    have hrmem : M.halfPlaneCover (C • v) ∈ Set.range r.curve := by
      rw [r.trace_eq_axis_image_of_covers hp B hBΓ hB htB hcovB]
      exact ⟨C • v, huB, rfl⟩
    exact Set.disjoint_left.mp hdisj hqmem hrmem
  have hne : hHyperbolicAxis D hD htD ≠ hHyperbolicAxis B hB htB := by
    intro he
    rw [he] at hno
    obtain ⟨u, _v, hu, _hv, _hne⟩ := (hHyperbolicAxis B hB htB).exists_two_points
    exact Set.disjoint_left.mp hno hu hu
  have hd := canonical_simple_hyperbolic_regions_disjoint_of_noncrossing
    (Γ.map realSLMobius) P.discrete hG D B hsD hsB hne hno
  have hwD : w ∈ hCanonicalRegion D := by
    rw [← hCz]
    exact (hCanonicalRegion_conjugation_mem A C z).mpr hz
  exact Set.disjoint_left.mp hd hwD hw

/-- Arbitrary, possibly infinite, pairwise disjoint original simple geodesic
families retain disjointness for their entire prescribed intrinsic tubes. -/
theorem OriginalClosedGeodesic.pairwiseDisjoint_tubularNeighborhood_collarHalfWidth
    (S : Set (OriginalClosedGeodesic M))
    (hsimple : ∀ q ∈ S,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hdisj : S.PairwiseDisjoint (fun q => Set.range q.curve)) :
    S.PairwiseDisjoint (fun q => q.tubularNeighborhood (collarHalfWidth q.length.toReal)) := by
  intro q hq r hr hqr
  exact q.disjoint_tubularNeighborhood_collarHalfWidth r (hsimple q hq) (hsimple r hr)
    (hdisj hq hr hqr)

end LowDimensionalTopology.Geometry.Surfaces
