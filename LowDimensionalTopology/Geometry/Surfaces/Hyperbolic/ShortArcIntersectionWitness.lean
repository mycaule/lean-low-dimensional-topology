/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ShortArcIntersectionReduction
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.TwoArcEssentialCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicShortArcData

/-! Closure of the chosen two arcs, with both the length and the crossing budget retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
local notation "C₀" => EssentialSimpleCircle X
local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hR hGeom
variable (M : HyperbolicSurfaceModel R.toRiemannSurface)
local notation "G₀" => OriginalClosedGeodesic M

theorem short_arc_count_le {N K j k : ℕ} (hK : 0 < K) (hN : 2 * K < N)
    (hj : j ≤ N ⌈/⌉ K) (hk : k ≤ j + 1) : K * k ≤ 3 * N := by
  have hn : K * (N ⌈/⌉ K - 1) < N := by
    by_contra! h
    have hle := (ceilDiv_le_iff_le_mul hK).mpr h
    have hpos : N ≤ K * (N ⌈/⌉ K) := (ceilDiv_le_iff_le_mul hK).mp le_rfl
    have hz : N ⌈/⌉ K ≠ 0 := by intro he; rw [he, mul_zero] at hpos; omega
    omega
  have hs : k ≤ N ⌈/⌉ K - 1 + 2 := by omega
  calc
    K * k ≤ K * (N ⌈/⌉ K - 1 + 2) := Nat.mul_le_mul_left _ hs
    _ ≤ 3 * N := by rw [Nat.mul_add]; omega

include hg hR in
theorem OriginalGeodesicShortArcPair.short_witness (q r : G₀)
    (hne : range q.curve ≠ range r.curve) (K : ℕ)
    (D : OriginalGeodesicShortArcPair q r K) :
    ∃ (c : C₀) (F : C(I, ℍ)), c.val = (D.P.trans D.Q.symm).toCircle ∧
      (∀ t, M.halfPlaneCover (F t) = c.val (Circle.expLoop t)) ∧
      (∀ t : I, (t : ℝ) ≤ 1/2 → F t ∈ D.L.carrier) ∧
      (∀ t : I, 1/2 < (t : ℝ) → M.halfPlaneCover (F t) ∈ range D.Q) ∧
      c.freeClass ∈ shortSimpleClasses R M
        (2 * K * q.length.toReal / (range q.curve ∩ range r.curve).ncard + r.length.toReal) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hl : M.halfPlaneCover '' D.L.carrier ≠ M.halfPlaneCover '' D.N.carrier := by
    rwa [D.L_trace, D.N_trace]
  obtain ⟨c, F, hc, hF, hu, hv, hd⟩ := exists_two_arc_essential_circle hp D.P D.Q
    D.endpoints_ne D.L D.N hl D.U D.V D.U_lift D.V_lift D.U_line D.V_line
    D.P_injective D.Q_injective D.separated
  exact ⟨c, F, hc, hF, hu, hv, mem_shortSimpleClasses_of_lift R hg hR M c F hF
    (hd.trans (add_le_add D.U_dist_le D.V_dist_le))⟩

end LowDimensionalTopology.Geometry.Surfaces
