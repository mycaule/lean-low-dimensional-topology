/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPhaseComposition
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffMirrorClock
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReflectionSideAction

/-! Pure phase comparison for actual original mirror realization records.
The fixed-side/reversed-clock and swapped-side/forward-clock cases both
invert the original doubled phase. The actual factory must separately
produce the literal clocks and the geometric half-period foot comparisons. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- The actual cuff clock and the actual two-side permutation always give
inverse doubled phase. Independent half-period changes of both actual feet
cancel after squaring. There is no assumption about a reflected foot being
pointwise equal to the old one. -/
theorem originalCuffTwistPhase_mirror_sq_of_side_permutation
    {X : Type} [TopologicalSpace X] {R S : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (ι : ℍ ≃ᵢ ℍ) (hcover : ∀ u, N.halfPlaneCover (ι u) = M.halfPlaneCover u)
    (e : Equiv.Perm (Fin 2))
    (hreverse : e = Equiv.refl (Fin 2) → ∀ t : ℝ, r.curve t = q.curve (-t))
    (hforward : e ≠ Equiv.refl (Fin 2) → ∀ t : ℝ, r.curve t = q.curve t)
    (a b : Fin 2 → range q.curve) (c : Fin 2 → range r.curve)
    (hpoint : ∀ s, (c s).val = (b s).val)
    (hhalf : ∀ s, originalCuffTwistPhase q hq (a (e s)) (b s) ^ 2 = 1) :
    originalCuffTwistPhase r hr (c 0) (c 1) ^ 2 =
      (originalCuffTwistPhase q hq (a 0) (a 1) ^ 2)⁻¹ := by
  by_cases he : e = Equiv.refl (Fin 2)
  · have hphase := originalCuffTwistPhase_of_reverse_curve_covering_isometry q r hq hr ι hcover
      (hreverse he) (b 0) (b 1) (c 0) (c 1) (hpoint 0) (hpoint 1)
    have hreplace := originalCuffTwistPhase_sq_eq_of_endpoint_halfperiods q hq
      (a 0) (a 1) (b 0) (b 1)
      (by simpa only [he, Equiv.refl_apply] using hhalf 0)
      (by simpa only [he, Equiv.refl_apply] using hhalf 1)
    rw [hphase, inv_pow, hreplace]
  · have he₀ : e 0 = 1 := by
      have hn : e 0 ≠ 0 := (finTwo_perm_fixed_iff_identity e 0).not.mpr he
      omega
    have he₁ : e 1 = 0 := by
      have hn : e 1 ≠ 1 := (finTwo_perm_fixed_iff_identity e 1).not.mpr he
      omega
    have hphase := originalCuffTwistPhase_of_same_curve_covering_isometry q r hq hr ι hcover
      (hforward he) (b 0) (b 1) (c 0) (c 1) (hpoint 0) (hpoint 1)
    have hreplace := originalCuffTwistPhase_sq_eq_of_endpoint_halfperiods q hq
      (a 1) (a 0) (b 0) (b 1)
      (by simpa only [he₀] using hhalf 0) (by simpa only [he₁] using hhalf 1)
    rw [hphase, hreplace, originalCuffTwistPhase_reverse q hq (a 0) (a 1), inv_pow]

/-- Pure phase closure for two actual original FN realization records.
The actual mirror factory supplies its whole covering isometry, literal
forward/reverse cuff clocks and actual half-period foot comparisons. -/
theorem OriginalFNRealization.phase_sq_eq_inv_of_mirror_clock
    {X : Type} [TopologicalSpace X] {R S : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (ι : ℍ ≃ᵢ ℍ) (hcover : ∀ u, N.halfPlaneCover (ι u) = M.halfPlaneCover u)
    (sideAction : Equiv.Perm (Fin (3 * g - 3) × Fin 2))
    (hfirst : ∀ s, (sideAction s).1 = s.1)
    (feet : ∀ s : Fin (3 * g - 3) × Fin 2, range (D.cuff s.1).curve)
    (hfeet : ∀ s, (feet s).val = (E.foot s).val)
    (hhalf : ∀ j s, originalCuffTwistPhase (D.cuff j) (D.simple j)
      (D.foot (j, cuffSideRestriction sideAction hfirst j s)) (feet (j, s)) ^ 2 = 1)
    (hclock : ∀ j, if sideAction (j, 0) = (j, 0)
      then ∀ t : ℝ, (E.cuff j).curve t = (D.cuff j).curve (-t)
      else ∀ t : ℝ, (E.cuff j).curve t = (D.cuff j).curve t)
    (j : Fin (3 * g - 3)) : E.phase j ^ 2 = (D.phase j ^ 2)⁻¹ := by
  let e := cuffSideRestriction sideAction hfirst j
  have hcondition : e = Equiv.refl (Fin 2) ↔ sideAction (j, 0) = (j, 0) :=
    (cuffSide_fixed_iff_identity sideAction hfirst j 0).symm
  apply originalCuffTwistPhase_mirror_sq_of_side_permutation
    (D.cuff j) (E.cuff j) (D.simple j) (E.simple j) ι hcover e
    (a := fun s => D.foot (j, s)) (b := fun s => feet (j, s))
    (c := fun s => E.foot (j, s))
  · intro he
    have h := hclock j
    rw [ite_eq_left (hcondition.mp he)] at h
    exact h
  · intro he
    have h := hclock j
    rw [ite_eq_right (fun hs => he (hcondition.mpr hs))] at h
    exact h
  · intro s
    exact (hfeet (j, s)).symm
  · exact hhalf j

end LowDimensionalTopology.Geometry.Teichmuller
