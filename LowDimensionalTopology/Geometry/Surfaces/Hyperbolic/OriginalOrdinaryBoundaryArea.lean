module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalInjectiveCoverArea
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalModelConvexCore
public import LowDimensionalTopology.Geometry.Fuchsian.Covolume.FiniteAreaFirstKind
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.GeneralizedFundamentalDomains

/-!
# Infinite original quotient area near an ordinary ideal point

A genuine wandering sphere neighborhood at an ideal boundary point contains
a connected lifted half-ball of infinite hyperbolic density area. The same
original covering is injective there, so its actual quotient image has
infinite area. No topological description of the ends is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology MeasureTheory
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

open DiscreteGroups Fuchsian Hyperbolic Mobius

local instance : MeasurableSpace ExtendedComplex := borel ExtendedComplex
local instance : BorelSpace ExtendedComplex := ⟨rfl⟩

private theorem boundary_halfBall_isConnected (p ε : ℝ) (hε : 0 < ε) :
    IsConnected (((↑) : ℍ → ℂ) ⁻¹' Metric.ball (p : ℂ) ε) := by
  let z : ℍ := ⟨⟨p, ε / 2⟩, by change 0 < ε / 2; positivity⟩
  refine ⟨⟨z, ?_⟩, ?_⟩
  · change dist (z : ℂ) (p : ℂ) < ε
    rw [Complex.dist_of_re_eq (by rfl)]
    change dist (ε / 2) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε / 2)]
    linarith
  · apply UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image.mp
    rw [image_preimage_eq_inter_range, UpperHalfPlane.range_coe]
    exact ((convex_ball (p : ℂ) ε).inter (convex_halfSpace_im_gt 0)).isPreconnected

private theorem boundary_halfBall_volume_top (p ε : ℝ) (hε : 0 < ε) :
    volume (((↑) : ℍ → ℂ) ⁻¹' Metric.ball (p : ℂ) ε) = ⊤ := by
  let V : Set ExtendedComplex := ((↑) : ℂ → ExtendedComplex) '' Metric.ball (p : ℂ) ε
  have hV : IsOpen V := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hp : ((p : ℂ) : ExtendedComplex) ∈ V :=
    ⟨(p : ℂ), Metric.mem_ball_self hε, rfl⟩
  have he : halfPlaneBoundaryPoint ⁻¹' V =
      ((↑) : ℍ → ℂ) ⁻¹' Metric.ball (p : ℂ) ε := by
    ext z
    constructor
    · rintro ⟨w, hw, he⟩
      change (z : ℂ) ∈ Metric.ball (p : ℂ) ε
      have hwz : w = (z : ℂ) := OnePoint.coe_injective he
      simpa only [hwz] using hw
    · intro hz
      exact ⟨(z : ℂ), hz, rfl⟩
  rw [← he]
  exact real_boundary_open_volume_top V hV p hp

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable {RY : RiemannSurface Y}

/-- A genuine wandering open sphere neighborhood of an ideal point has
infinite actual area after projection by the unchanged original cover. -/
theorem HyperbolicSurfaceModel.areaMeasure_wandering_boundary_neighborhood
    (M : HyperbolicSurfaceModel RY) (q : complexMobiusGroup)
    (hq : q.val '' extendedUnitDisc = openHalfPlaneSet)
    (N : Set ExtendedComplex) (hN : IsOpen N)
    (hwand : ∀ g : M.group, g ≠ 1 → Disjoint (g.val.val '' N) N)
    (p : ℝ) (hp : q.val.symm ((p : ℂ) : ExtendedComplex) ∈ N) :
    M.areaMeasure (M.discCover '' (Subtype.val ⁻¹' N)) = ⊤ := by
  let P := originalHyperbolicDiscGroup M
  let E := geometricHalfPlaneChart P.asFuchsianDisc q hq
  have hV : IsOpen (((↑) : ℂ → ExtendedComplex) ⁻¹' (q.val '' N)) :=
    ((mobiusBoundaryHomeomorph q).isOpenMap _ hN).preimage OnePoint.continuous_coe
  have hpV : (p : ℂ) ∈ ((↑) : ℂ → ExtendedComplex) ⁻¹' (q.val '' N) :=
    ⟨q.val.symm ((p : ℂ) : ExtendedComplex), hp, q.val.apply_symm_apply _⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV (p : ℂ) hpV
  let S : Set ℍ := ((↑) : ℍ → ℂ) ⁻¹' Metric.ball (p : ℂ) ε
  let U : Set extendedUnitDisc := E.symm '' S
  have hSo : IsOpen S := Metric.isOpen_ball.preimage UpperHalfPlane.continuous_coe
  have hUo : IsOpen U := E.symm.isOpenMap _ hSo
  have hUc : IsConnected U :=
    (boundary_halfBall_isConnected p ε hε).image _ E.symm.continuous.continuousOn
  have hUN : U ⊆ Subtype.val ⁻¹' N := by
    rintro _ ⟨z, hz, rfl⟩
    have he : q.val (E.symm z).val = halfPlaneBoundaryPoint z := by
      have hh := geometricHalfPlaneChart_extended P.asFuchsianDisc q hq (E.symm z)
      change halfPlaneBoundaryPoint (E (E.symm z)) = q.val (E.symm z).val at hh
      simpa only [E.apply_symm_apply] using hh.symm
    apply q.val.injective.mem_set_image.mp
    rw [he]
    exact hball hz
  have hinj : Set.InjOn M.discCover U := by
    intro x hx y hy hxy
    have hquot :
        mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) x =
          mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) y := by
      apply M.homeomorph.symm.injective
      change M.discCover x = M.discCover y
      exact hxy
    obtain ⟨g, hg⟩ := Quotient.exact hquot
    by_cases hg1 : g = 1
    · subst g
      apply Subtype.ext
      have hval := congrArg
        (Subtype.val : (unitDiscMobiusInvariantDomain M.group M.invariant).carrier → ExtendedComplex) hg
      change (1 : M.group) • y.val = x.val at hval
      rw [one_smul] at hval
      exact hval.symm
    · exact False.elim (Set.disjoint_left.mp (hwand g hg1)
        ⟨y.val, hUN hy, congrArg Subtype.val hg⟩ (hUN hx))
  have harea : discHyperbolicArea (discFiniteHomeomorph '' U) = volume S := by
    calc
      _ = P.area U := (P.area_apply U hUo.measurableSet).symm
      _ = geometricModelArea P.asFuchsianDisc U := by
        rw [geometricModelArea_asUnitDisc]
        rfl
      _ = volume (E '' U) :=
        geometricModelArea_eq_halfPlaneChart P.asFuchsianDisc q hq U hUo.measurableSet
      _ = volume S := by
        change volume (E '' (E.symm '' S)) = volume S
        apply congrArg (fun T : Set ℍ => (volume : Measure ℍ) T)
        ext z
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          simpa only [E.apply_symm_apply] using hw
        · intro hz
          exact ⟨E.symm z, ⟨z, hz, rfl⟩, E.apply_symm_apply z⟩
  have htop : M.areaMeasure (M.discCover '' U) = ⊤ :=
    (M.areaMeasure_discCover_image_of_injOn U hUo hUc hinj).trans
      (harea.trans (boundary_halfBall_volume_top p ε hε))
  exact top_unique (htop ▸ measure_mono (image_mono hUN))

end LowDimensionalTopology.Geometry.Surfaces
