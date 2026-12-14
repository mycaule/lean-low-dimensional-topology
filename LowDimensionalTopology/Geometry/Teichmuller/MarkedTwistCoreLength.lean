/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTwistDeckLength
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawCuffPhase
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPlaneLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffTraceIsometricImage

/-! Preservation of the twisting curve for the actual smooth representative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic Fuchsian MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open AngularTwist
local notation "Deck" => SL(2, ℝ)

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)

variable {M : HyperbolicSurfaceModel R.toRiemannSurface}
variable (q : OriginalClosedGeodesic M)
variable (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
variable {Γ : Subgroup Deck}
variable (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
variable (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
variable (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
variable (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))

include hq hp hAΓ hcov hQA in
set_option backward.isDefEq.respectTransparency false in
/-- The entire twisting curve lifts through a single isometry along its axis.
This also covers a nonseparating twist without choosing a pants decomposition. -/
theorem markedGeodesicLength_twist_core (t : ℝ) :
    let := R.toRiemannAtlas.toChartedSpace
    ∀ (m : LiZhongQC.MarkedRS X) (F : ℍ ≃ₜ ℍ),
      (∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
        (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z) →
      LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
        (Γ.map (MulAut.conj Q).toMonoidHom) F)
        (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m.marking F) →
      ∀ n : MarkedRiemannSurface.{0, 0} R,
        Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) m =
          TeichmullerSpace.toSource R (TeichmullerSpace.mk n) →
        markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus q.toLoop (TeichmullerSpace.mk n) =
          q.length.toReal := by
  let := R.toRiemannAtlas.toChartedSpace
  dsimp only
  intro m F hF hU n hn
  obtain ⟨f, hf, hhom, hsame⟩ := exists_same_target_native_marking R hg hgenus m
  let n' := MarkedRiemannSurface.ofSourceRepresentative (R := R) m f hf
  have hnn : TeichmullerSpace.mk n = TeichmullerSpace.mk n' :=
    TeichmullerSpace.toSource_injective R (hn.symm.trans hsame.symm)
  obtain ⟨N, _⟩ := exists_hyperbolicSurfaceModel_of_uniformization
    m.X.toNative.toRiemannSurface (NormalizedCoefficientTransport.source_uniformization_toNative m.X hU)
  obtain ⟨L, B, hL, hB⟩ := originalCuff_raw_marking_exists_axis_realSL q hq hp A Q s hs hAΓ
    hcov hQA m.X m.marking F t hF hU N
  let E : C(range q.curve, m.X.carrier) :=
    ⟨fun z => m.marking z.val, m.marking.continuous.comp continuous_subtype_val⟩
  have hE : Function.Injective E := fun _ _ h => Subtype.ext (m.marking.injective h)
  obtain ⟨u, hu, _, _, _, hlen⟩ := q.exists_simple_image_of_trace_covering_realSL
    (N := N) hq L hL B E hE hB
  have hufree : LiZhongQC.FreelyHomotopic
      ⟨m.marking q.toLoop.1, q.toLoop.2.map m.marking.continuous⟩ u.toLoop := by
    apply LiZhongQC.s30b_fh_of_eq
    intro a
    exact (hu a).symm
  have hfree : LiZhongQC.FreelyHomotopic
      ⟨n'.markingMap q.toLoop.1, q.toLoop.2.map n'.markingMap.continuous⟩ u.toLoop :=
    LiZhongQC.s30b_fh_trans
      (LiZhongQC.s30b_fh_symm (LiZhongQC.s30b_fh_of_homotopic hhom q.toLoop)) hufree
  rw [hnn, markedGeodesicLength_mk_eq R (Nat.succ_le_of_lt hg) hgenus q.toLoop n' N u hfree,
    hlen]

end LowDimensionalTopology.Geometry.Teichmuller
