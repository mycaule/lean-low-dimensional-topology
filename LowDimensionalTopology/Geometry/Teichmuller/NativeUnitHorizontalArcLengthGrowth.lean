module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeUnitHorizontalArcBoundedShortening
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHorizontalHomotopyMinimum

/-!
# Invariant length and image-length growth of the same unit-horizontal arcs

The exact native length of the existing unit-trajectory arc is also its
reparametrization-invariant length: the fixed endpoint homotopy minimum
gives the lower bound, and the identity clock gives the upper bound.

The image-length consequence constructs an actual path lift in the supplied
uniformization. It retains the same original trajectory, differential, map,
and invariant image length, with one constant before all covering data.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The original unit-horizontal arc has invariant quadratic length exactly
twice its actual trajectory radius. This uses its true fixed endpoint
homotopy minimum, not an assumption that arbitrary clocks preserve length. -/
theorem native_unitHorizontalArc_invariantLength
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
      (p : UpperHalfPlane → X) (_hp : IsUniformization Γ p)
      (c : C(ℝ, X)), s26v_IsTraj (q : X → ℂ → ℂ) c →
      ∀ T : ℝ, 0 < T →
        phiLengthPathInv (q : X → ℂ → ℂ) (s26v_arc c T) = ENNReal.ofReal (2 * T) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro Γ p hp c hc T hT
  let α := s26v_arc c T
  obtain ⟨hhorizontal, hlength⟩ := LiZhongQC.s26v_arc_props q.property hc hT
  have hfinite : phiLengthPath (q : X → ℂ → ℂ) α < ⊤ :=
    hlength.trans_lt ENNReal.ofReal_lt_top
  have hinv : phiLengthPathInv (q : X → ℂ → ℂ) α ≤
      phiLengthPath (q : X → ℂ → ℂ) α := by
    unfold phiLengthPathInv
    refine iInf_le_of_le id (iInf_le_of_le continuous_id
      (iInf_le_of_le rfl (iInf_le_of_le rfl (iInf_le_of_le monotone_id ?_))))
    simpa only [Path.reparam_id] using
      (le_rfl : phiLengthPath (q : X → ℂ → ℂ) α ≤ phiLengthPath (q : X → ℂ → ℂ) α)
  apply le_antisymm
  · exact hinv.trans_eq hlength
  · calc
      ENNReal.ofReal (2 * T) = phiLengthPath (q : X → ℂ → ℂ) α := hlength.symm
      _ ≤ phiLengthPathInv (q : X → ℂ → ℂ) α :=
        nativeHorizontalArc_length_le_homotopic R q hq Γ p hp
          (c (-T)) (c T) α α hhorizontal hfinite (Path.Homotopic.refl α)

/-- The actual image of every original unit-horizontal trajectory arc has
length at least its explicit `2T` source length minus one uniform constant,
in additive ENNReal form. Its fixed lift is constructed from the supplied
covering; neither a lift, finite length, nor a minimum is a caller input. -/
theorem native_unitHorizontalArc_imageLength_lowerBound
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ (f : X ≃ₜ X),
      ContinuousMap.Homotopic (f : C(X, X)) (ContinuousMap.id X) →
      ∃ M : ℝ, 0 < M ∧
        ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
          (p : UpperHalfPlane → X) (_hp : IsUniformization Γ p)
          (c : C(ℝ, X)), s26v_IsTraj (q : X → ℂ → ℂ) c →
          ∀ T : ℝ, 0 < T →
            ENNReal.ofReal (2 * T) ≤
              phiLengthPathInv (q : X → ℂ → ℂ) ((s26v_arc c T).map f.continuous) +
                ENNReal.ofReal M := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro f hhom
  obtain ⟨M, hM, hshort⟩ := native_unitHorizontalArc_boundedShortening R q hq f hhom
  refine ⟨M, hM, ?_⟩
  intro Γ p hp c hc T hT
  let α := s26v_arc c T
  obtain ⟨z, hz⟩ := hp.2.2.1 (c (-T))
  have hα0 : α.toContinuousMap 0 = p z := α.source.trans hz.symm
  let A : C(unitInterval, UpperHalfPlane) := hp.1.liftPath α.toContinuousMap z hα0
  let L : Path z (A 1) := ⟨A, hp.1.liftPath_zero α.toContinuousMap z hα0, rfl⟩
  have hL (t : unitInterval) : p (L t) = α t :=
    congrFun (hp.1.liftPath_lifts α.toContinuousMap z hα0) t
  have hbound := hshort Γ p hp c hc T hT z (A 1) L hL
  calc
    ENNReal.ofReal (2 * T) = phiLengthPathInv (q : X → ℂ → ℂ) α :=
      (native_unitHorizontalArc_invariantLength R q hq Γ p hp c hc T hT).symm
    _ ≤ _ := hbound

end LowDimensionalTopology.Geometry.Teichmuller
