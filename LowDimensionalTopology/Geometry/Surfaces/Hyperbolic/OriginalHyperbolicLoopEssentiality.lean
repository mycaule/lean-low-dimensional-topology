/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the credited Li-Zhong-QC covering and free-homotopy interfaces; see
THIRD_PARTY_NOTICES.md. No compactness of the covering quotient is assumed.
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedGeodesicExistence
public import LowDimensionalTopology.Geometry.Mobius.Dynamics.EllipticFixedPoints

/-! # Essential loops in the actual hyperbolic covering

Triviality of the full projective deck element detects precisely free
null-homotopy. This applies to the noncompact intrinsic cut extension too.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius DiscreteGroups

/-- The actual full covering element is projectively trivial exactly when
its loop is freely null-homotopic. No compactness or primitive-period input
is needed. -/
theorem isNullHomotopicLoop_iff_cover_eq_one
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : LiZhongQC.IsUniformization Γ p)
    {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hA : A ∈ Γ)
    {α : LiZhongQC.Loop X} (hcov : LiZhongQC.Covers p A α) :
    IsNullHomotopicLoop α ↔ realSLMobius A = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu⟩ := hp.2.2.1 x
    let d : C(I, ℍ) := ContinuousMap.const I u
    have hd (t : I) : p (d t) = (constantLoop x).2 t := hu
    obtain ⟨C, hC, he⟩ := LiZhongQC.s30a_fh_fwd hp hA hcov hx d hd
    have hfix : (C * A * C⁻¹) • u = u := he.symm
    have htriv : realSLMobius (C * A * C⁻¹) = 1 := by
      rcases LiZhongQC.s27g_actsFreely hp (C * A * C⁻¹)
        (Γ.mul_mem (Γ.mul_mem hC hA) (Γ.inv_mem hC)) u hfix with h | h
      · rw [h, map_one]
      · rw [h, realSLMobius_neg, map_one]
    have h := congrArg (fun f : complexMobiusGroup =>
      (realSLMobius C)⁻¹ * f * realSLMobius C) htriv
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
      mul_one, one_mul] using h
  · intro hAone
    have hact (u : ℍ) : A • u = u := by
      apply halfPlaneBoundaryPoint_injective
      exact (realSLMobius_action A u).symm.trans
        (congrArg (fun f : complexMobiusGroup => f.val (halfPlaneBoundaryPoint u)) hAone)
    let d : C(I, ℍ) := ContinuousMap.const I UpperHalfPlane.I
    have hd : d 1 = A • d 0 := (hact UpperHalfPlane.I).symm
    exact ⟨p UpperHalfPlane.I,
      LiZhongQC.s30a_fh_bwd hp hA hcov d hd (constantLoop (p UpperHalfPlane.I))
        (fun _ => rfl)⟩

/-- Actual locally minimizing closed geodesics are essential even on the
noncompact exact-stabilizer extension of a cut component. -/
theorem OriginalClosedGeodesic.not_nullHomotopic_of_actual_cover
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M) :
    ¬ IsNullHomotopicLoop q.toLoop := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, _ht⟩ := q.exists_actual_hyperbolic_cover hp
  exact fun h => hA ((isNullHomotopicLoop_iff_cover_eq_one hp hAΓ hcov).mp h)

end LowDimensionalTopology.Geometry.Surfaces
