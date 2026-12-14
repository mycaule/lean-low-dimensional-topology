/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularOtherCuffStraightness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativeAtlas
public import LowDimensionalTopology.Geometry.Teichmuller.LocalHyperbolicAtlasCurveLifts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PeriodicLocalGeodesicTrace

/-! Every other actual simple disjoint cuff is identified in the native
geometry of the same raw target, retaining its full original clock. The
compact support avoidance and the target line germs are derived. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X : Type} [TopologicalSpace X]
variable {R : ClosedRiemannSurface X}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface}
variable (q r : OriginalClosedGeodesic M)
variable (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
variable (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
variable (hdisj : Disjoint (range q.curve) (range r.curve))
variable {Γ : Subgroup Deck}
variable (hp : let := R.toRiemannAtlas.toChartedSpace;
  LiZhongQC.IsUniformization Γ M.halfPlaneCover)
variable (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
variable (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
variable (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
variable (S : LiZhongQC.ClosedRS.{0}) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ) (t : ℝ)
variable (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
  (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
variable (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
  (Γ.map (MulAut.conj Q).toMonoidHom) F)
  (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))

include hq hr hdisj hp hAΓ hcov hQA hF hU in
/-- A full native line lift for the unchanged other marked cuff is
constructed from the same actual raw angular solution. -/
theorem originalOtherCuff_marked_native_hLine_lift
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) :
    ∃ (f : C(ℝ, ℍ)) (L : Set ℍ),
      (∀ a, N.halfPlaneCover (f a) = m (r.curve a)) ∧ IsHalfPlaneHLine L ∧ range f ⊆ L := by
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let T := angularRawInverseChart pQ m (canonicalBandWidth s hs) s t
  have hSL := originalCuff_raw_native_cover_realSL_germ q hq hp A Q s hs hAΓ hcov hQA
    S m F t hF hU N
  have hstraight := originalOtherCuff_raw_inverse_atlas_straight q r hq hr hdisj
    hp A Q s hs hAΓ hcov hQA m t
  exact Teichmuller.OriginalClosedGeodesic.exists_native_hLine_lift_of_hyperbolic_chart_germs
    N T hSL r m hstraight

include hq hr hdisj hp hAΓ hcov hQA hF hU in
/-- The actual marked trace of every disjoint source cuff is its selected
native target geodesic in the same full oriented free homotopy class. -/
theorem originalOtherCuff_marked_trace_eq_of_raw_analytic
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) (rTarget : OriginalClosedGeodesic N)
    (hfree : LiZhongQC.FreelyHomotopic
      ⟨m r.toLoop.1, r.toLoop.2.map m.continuous⟩ rTarget.toLoop) :
    m '' range r.curve = range rTarget.curve := by
  obtain ⟨f, L, hproj, hL, hfL⟩ := originalOtherCuff_marked_native_hLine_lift q r hq hr hdisj hp
    A Q s hs hAΓ hcov hQA S m F t hF hU N
  exact r.mapped_trace_eq_of_local_lift rTarget m m.continuous m.injective.injOn f hproj
    (fun _ => ⟨L, hL, Eventually.of_forall (fun a => hfL (mem_range_self a))⟩) hfree

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
