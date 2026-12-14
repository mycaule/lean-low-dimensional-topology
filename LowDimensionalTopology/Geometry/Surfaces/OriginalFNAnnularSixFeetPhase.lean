module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNAnnularFixedFootPhase
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalShortestSeamLabeledFeet

/-! The actual six annular feet, in the specified annular comparison of
any original FN component, project to the original selected half-phases.
No word choices, extra target certificates or preferred seed are required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Surfaces Fuchsian

/-- Every one of the six specified actual feet is an original annular
boundary point fixed by the original quotient reflection. -/
theorem annularSixFeet_original_frontier_and_fixed
    (E r x : ℝ) (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 0).OrthogonalAt K12 p12)
    (h21 : (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 1).OrthogonalAt K12 p21)
    (h23 : (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 1).OrthogonalAt K23 p23)
    (h32 : (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 2).OrthogonalAt K23 p32)
    (h31 : (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 2).OrthogonalAt K31 p31)
    (h13 : (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 0).OrthogonalAt K31 p13)
    (i : Fin 6) :
    let G := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
    let N := threeBoundaryQuotientModel G (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
    let y := N.halfPlaneCover (![p12, p21, p23, p32, p31, p13] i)
    y ∈ frontier (threeBoundaryOpenCore G (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin)) ∧
      annularPairDiscQuotientReflection E r x hE hr hin hout y = y := by
  let G := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
  let N := threeBoundaryQuotientModel G (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
  let U := threeBoundaryOpenCore G (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin)
  let J := annularPairDiscQuotientReflection E r x hE hr hin hout
  obtain ⟨_hfront, hBfront⟩ := annularSixFeet_original_cuff_images_subset_frontier
    E r x hE hr hin hout K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hzero (u : ℍ) (hu : u ∈ K12.carrier)
      (he : N.halfPlaneCover u = N.halfPlaneCover p21 ∨ N.halfPlaneCover u = N.halfPlaneCover p12) :
      N.halfPlaneCover u ∈ frontier U ∧ J (N.halfPlaneCover u) = N.halfPlaneCover u := by
    refine ⟨hBfront 0 ⟨u, hu, rfl⟩, ?_⟩
    exact (annularSixFeet_original_fixed_point_on_cuff_iff E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
      0 (N.halfPlaneCover u) ⟨u, hu, rfl⟩).mpr he
  have hone (u : ℍ) (hu : u ∈ K31.carrier)
      (he : N.halfPlaneCover u = N.halfPlaneCover p13 ∨ N.halfPlaneCover u = N.halfPlaneCover p31) :
      N.halfPlaneCover u ∈ frontier U ∧ J (N.halfPlaneCover u) = N.halfPlaneCover u := by
    refine ⟨hBfront 1 ⟨u, hu, rfl⟩, ?_⟩
    exact (annularSixFeet_original_fixed_point_on_cuff_iff E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
      1 (N.halfPlaneCover u) ⟨u, hu, rfl⟩).mpr he
  have htwo (u : ℍ) (hu : u ∈ K23.carrier)
      (he : N.halfPlaneCover u = N.halfPlaneCover p32 ∨ N.halfPlaneCover u = N.halfPlaneCover p23) :
      N.halfPlaneCover u ∈ frontier U ∧ J (N.halfPlaneCover u) = N.halfPlaneCover u := by
    refine ⟨hBfront 2 ⟨u, hu, rfl⟩, ?_⟩
    exact (annularSixFeet_original_fixed_point_on_cuff_iff E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
      2 (N.halfPlaneCover u) ⟨u, hu, rfl⟩).mpr he
  fin_cases i
  · exact hzero p12 h12.2.1 (Or.inr rfl)
  · exact hzero p21 h21.2.1 (Or.inl rfl)
  · exact htwo p23 h23.2.1 (Or.inr rfl)
  · exact htwo p32 h32.2.1 (Or.inl rfl)
  · exact hone p31 h31.2.1 (Or.inr rfl)
  · exact hone p13 h13.2.1 (Or.inl rfl)

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

/-- Identify the original cuff by its actual point. Distinct cuff traces
are disjoint, so the copy produced by the intrinsic annular comparison has
precisely the caller's original global cuff index. -/
theorem OriginalFNRealization.half_phase_of_given_annular_fixed_point
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (z : M.discCover ⁻¹' (D.component a).val)
    (T : OriginalPantsAnnularClockLift M (D.component a).val z)
    (y : MobiusDomainQuotient
      ((annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData).domain)
    (hy : y ∈ frontier (threeBoundaryOpenCore
      (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData
      (annularPairReflectionDiscGroup_nonElementary T.E T.r T.x T.hE T.hr T.hin)))
    (hfix : annularPairDiscQuotientReflection T.E T.r T.x T.hE T.hr T.hin T.hout y = y)
    (j : Fin (3 * g - 3)) (c : range (D.cuff j).curve) (hc : c.val = T.project y) :
    ∃ s : Fin 2, originalCuffTwistPhase (D.cuff j) (D.simple j) (D.foot (j, s)) c ^ 2 = 1 := by
  obtain ⟨⟨j', s⟩, b, hb, hphase⟩ := D.exists_half_phase_of_given_annular_fixed_point a z T y hy hfix
  have hindex : j' = j := by
    by_contra hn
    have hdis := D.decomposing.1.2 (mem_range_self j') (mem_range_self j)
      (fun he => hn (D.distinct he))
    have hpoint : b.val = c.val := hb.trans hc.symm
    exact disjoint_left.mp hdis b.property (hpoint.symm ▸ c.property)
  cases hindex
  have he : b = c := Subtype.ext (hb.trans hc.symm)
  exact ⟨s, he ▸ hphase⟩

set_option backward.isDefEq.respectTransparency false in
/-- Any of the six specified actual annular feet has an original selected
FN half-phase at whichever prescribed original cuff contains its projection. -/
theorem OriginalFNRealization.given_annular_six_feet_half_phase
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (z : M.discCover ⁻¹' (D.component a).val)
    (T : OriginalPantsAnnularClockLift M (D.component a).val z)
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 0).OrthogonalAt K12 p12)
    (h21 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 1).OrthogonalAt K12 p21)
    (h23 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 1).OrthogonalAt K23 p23)
    (h32 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 2).OrthogonalAt K23 p32)
    (h31 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 2).OrthogonalAt K31 p31)
    (h13 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 0).OrthogonalAt K31 p13)
    (i : Fin 6) (j : Fin (3 * g - 3)) (c : range (D.cuff j).curve)
    (hc : c.val = T.project (T.model.halfPlaneCover (![p12, p21, p23, p32, p31, p13] i))) :
    ∃ s : Fin 2, originalCuffTwistPhase (D.cuff j) (D.simple j) (D.foot (j, s)) c ^ 2 = 1 := by
  obtain ⟨hy, hfix⟩ := annularSixFeet_original_frontier_and_fixed T.E T.r T.x T.hE T.hr T.hin T.hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 i
  exact D.half_phase_of_given_annular_fixed_point a z T
    (T.model.halfPlaneCover (![p12, p21, p23, p32, p31, p13] i)) hy hfix j c hc

end LowDimensionalTopology.Geometry.Teichmuller
