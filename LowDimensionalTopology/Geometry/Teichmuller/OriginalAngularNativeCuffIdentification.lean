/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawCuffStraightness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativeAtlas
public import LowDimensionalTopology.Geometry.Teichmuller.LocalHyperbolicAtlasCurveLifts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PeriodicLocalGeodesicTrace

/-! The image of the literal original cuff under the canonical raw
marking has an actual native geodesic line lift. Full free homotopy then
identifies its entire trace with the actual target geodesic. Native
analyticity and all isometry germs come from the same raw QC solution. -/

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
variable (q : OriginalClosedGeodesic M)
variable (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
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

include hq hp hAΓ hcov hQA hF hU in
/-- The native lift of the actual marked original full curve and its
complete supporting line are constructed from the raw analytic atlas. -/
theorem originalCuff_marked_native_hLine_lift
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) :
    ∃ (f : C(ℝ, ℍ)) (L : Set ℍ),
      (∀ a, N.halfPlaneCover (f a) = m (q.curve a)) ∧ IsHalfPlaneHLine L ∧ range f ⊆ L := by
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let T := angularRawInverseChart pQ m (canonicalBandWidth s hs) s t
  have hSL := originalCuff_raw_native_cover_realSL_germ q hq hp A Q s hs hAΓ hcov hQA
    S m F t hF hU N
  have hstraight : ∀ a : ℝ, ∃ (i : AngularRawInverseIndex pQ m (canonicalBandWidth s hs) s t)
      (L : Set ℍ), m (q.curve a) ∈ (T i).source ∧ IsHalfPlaneHLine L ∧
        ∀ᶠ b in 𝓝 a, T i (m (q.curve b)) ∈ L := by
    intro a
    obtain ⟨i, hi, hnear⟩ := originalCuff_raw_inverse_atlas_straight q hq hp
      A Q s hs hAΓ hcov hQA m t a
    exact ⟨i, (HalfPlaneLine.vertical 0).carrier, hi, (HalfPlaneLine.vertical 0).isHLine, hnear⟩
  exact Teichmuller.OriginalClosedGeodesic.exists_native_hLine_lift_of_hyperbolic_chart_germs
    N T hSL q m hstraight

include hq hp hAΓ hcov hQA hF hU in
/-- The whole literal marked cuff trace is the selected actual target
geodesic trace in its full oriented free homotopy class. No target trace,
length, or selected-foot equation is an input. -/
theorem originalCuff_marked_trace_eq_of_raw_analytic
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) (r : OriginalClosedGeodesic N)
    (hfree : LiZhongQC.FreelyHomotopic
      ⟨m q.toLoop.1, q.toLoop.2.map m.continuous⟩ r.toLoop) :
    m '' range q.curve = range r.curve := by
  obtain ⟨f, L, hproj, hL, hfL⟩ := originalCuff_marked_native_hLine_lift q hq hp
    A Q s hs hAΓ hcov hQA S m F t hF hU N
  exact q.mapped_trace_eq_of_local_lift r m m.continuous m.injective.injOn f hproj
    (fun _ => ⟨L, hL, Eventually.of_forall (fun a => hfL (mem_range_self a))⟩) hfree

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
