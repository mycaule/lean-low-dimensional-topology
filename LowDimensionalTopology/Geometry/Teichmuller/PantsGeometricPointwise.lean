/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsCyclicGapCode
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNonCuffGapClocks
public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNAnnularSixFeetPhase
public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNSinglePointSeamClock

/-! The period code of every non-cuff simple geodesic in a single marked metric. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

open scoped UpperHalfPlane
open Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc)

local notation "J₀" => Fin (3 * g - 3)

/-- All ordinary seam feet of either copy of the given cuff. Lifts
and orientations are deliberately free. -/
def IsGlobalSeamFoot (j : J₀) (z : X) : Prop :=
  ∃ (s : Fin 2) (c : range (D.cuff j).curve), c.val = z ∧
    originalCuffTwistPhase (D.cuff j) (D.simple j) (D.foot (j,s)) c ^ 2 = 1

variable (x : (Fin (3 * g - 3) → Ioi (0 : ℝ)) × (Fin (3 * g - 3) → ℝ))
    (hlen : ∀ j, (D.cuff j).length.toReal = (x.1 j).val)
    (hphase : ∀ j, Circle.exp (2 * Real.pi / (D.cuff j).length.toReal * x.2 j) = D.phase j)

include hlen hphase in
set_option maxHeartbeats 440000 in
theorem geometricFootClockSpacing :
    FootClockSpacing x M.halfPlaneCover (fun j : J₀ => range (D.cuff j).curve) (IsGlobalSeamFoot D) := by
  unfold FootClockSpacing
  rintro j β hβ ht s ⟨u,c,hc,h₀⟩ ⟨v,e,he,h₁⟩
  obtain ⟨a,m,_,h⟩ := D.unit_clock_difference_of_seam_half_phases j (x.2 j) (hphase j)
    β hβ ht.symm c e u v 0 s hc.symm he.symm h₀ h₁
  rw [sub_zero,hlen] at h
  exact ⟨a,m,h⟩

include hlen in
set_option maxHeartbeats 440000 in
theorem geometric_pants_gap {b : EssentialSimpleFreeClass X}
    (P : OriginalFNNonCuffPeriodData D b) (gap : Fin P.n) :
    ∃ α β : ℝ → ℍ, IsHGeodesicParam α ∧ IsHGeodesicParam β ∧
      range α = range (fun t => P.period.normalizer gap.castSucc • imaginaryAxisParam t) ∧
      range β = range (fun t => P.period.normalizer gap.succ • imaginaryAxisParam t) ∧
      IsGlobalSeamFoot D (P.period.label gap.castSucc) (M.halfPlaneCover (α 0)) ∧
      IsGlobalSeamFoot D (P.period.label gap.succ) (M.halfPlaneCover (β 0)) ∧
      IsPantsGapFormula x α β := by
  obtain ⟨a,z,T,K12,K23,K31,p12,p21,p23,p32,p31,p13,_,_,h12,h21,h23,h32,h31,h13,
    i,j,k,α,β,hα,hβ,rα,rβ,tα,tβ,⟨l,hl⟩,⟨m,hm⟩,h⟩ := P.exists_gap_chord_clocks gap
  have hf := D.given_annular_six_feet_half_phase a z T
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  refine ⟨α,β,hα,hβ,rα,rβ,?_,?_,?_⟩
  · let c : range (D.cuff (P.period.label gap.castSucc)).curve :=
      ⟨_,tα ▸ mem_image_of_mem M.halfPlaneCover (mem_range_self (0 : ℝ) (f := α))⟩
    obtain ⟨s,hs⟩ := hf l _ c hl
    exact ⟨s,c,rfl,hs⟩
  · let c : range (D.cuff (P.period.label gap.succ)).curve :=
      ⟨_,tβ ▸ mem_image_of_mem M.halfPlaneCover (mem_range_self (0 : ℝ) (f := β))⟩
    obtain ⟨s,hs⟩ := hf m _ c hm
    exact ⟨s,c,rfl,hs⟩
  · obtain ⟨perm,hperm⟩ := D.given_annular_half_cuff_lengths a z T
    let idx (l : Fin 3) := (inc.copy.symm (a,perm l)).1
    refine ⟨idx i,idx j,idx k,?_⟩
    simp only [hperm,hlen] at h
    exact h

include hlen hphase in
set_option maxHeartbeats 440000 in
theorem geometric_pointwise_pants_period {b : EssentialSimpleFreeClass X}
    (P : OriginalFNNonCuffPeriodData D b) :
    PointwisePantsPeriod x P.geodesic.length.toReal := by
  let _ := R.toRiemannAtlas.toChartedSpace
  refine pointwisePantsPeriod_of_geometric_gaps (geometricFootClockSpacing D x hlen hphase)
    P.period P.positive (fun z => ?_) (geometric_pants_gap D x hlen P)
  exact ((P.uniformization.2.2.2 _ _).mpr ⟨_,P.period.deck_mem,rfl⟩).symm

end LowDimensionalTopology.Geometry.Teichmuller
