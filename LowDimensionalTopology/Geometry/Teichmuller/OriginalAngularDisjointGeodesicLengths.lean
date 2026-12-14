/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularOtherCuffStraightness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativeAtlas
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffChartIsometricImage
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedLengthSpectrum

/-! An actual raw angular deformation preserves the complete length of
every disjoint simple geodesic. The unchanged exterior inverse charts
retain its whole original clock and produce its actual native geodesic
image, including every BV prefix of the same full traversal. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => SL(2, ℝ)

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (hdisj : Disjoint (range q.curve) (range r.curve))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (S : LiZhongQC.ClosedRS.{0}) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ) (t : ℝ)
    (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
      (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
    (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
      (Γ.map (MulAut.conj Q).toMonoidHom) F)
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))

include hq hr hdisj hp hAΓ hcov hQA hF hU in
set_option backward.isDefEq.respectTransparency false in
/-- A disjoint actual simple geodesic has its literal raw marked image
as a native simple geodesic, with every BV prefix and full length equal. -/
theorem originalDisjointGeodesic_exists_full_length_raw_image
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) :
    ∃ u : OriginalClosedGeodesic N,
      (∀ a : ℝ, u.curve a = m (r.curve a)) ∧
      Function.Injective (u.periodic.lift : AddCircle (1 : ℝ) → S.carrier) ∧
      (∀ v : I, N.rectifiableCurveLength (originalCuffPrefixPiece u v) =
        M.rectifiableCurveLength (originalCuffPrefixPiece r v)) ∧ u.length = r.length := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨B, hBΓ, hBcov, hBne, hBhyper⟩ := r.exists_actual_hyperbolic_cover hp
  let L := hHyperbolicAxis B hBne hBhyper
  have haxis : range r.curve = M.halfPlaneCover '' L.carrier :=
    r.trace_eq_axis_image_of_covers hp B hBΓ hBne hBhyper hBcov
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  let T := angularRawInverseChart pQ m θ s t
  let E : C(range r.curve, S.carrier) :=
    ⟨fun z => m z.val, m.continuous.comp continuous_subtype_val⟩
  have hE : Function.Injective E := fun _ _ h => Subtype.ext (m.injective h)
  have hSL := originalCuff_raw_native_cover_realSL_germ q hq hp A Q s hs hAΓ hcov hQA
    S m F t hF hU N
  have hdis := originalCuff_compact_support_disjoint_other_cuff q r hq hr hdisj
    hp A Q s hs hAΓ hcov hQA
  obtain ⟨htop, _hcover⟩ := originalCuff_raw_chart_topology q hq hp A Q s hs hAΓ hcov hQA m t
  let v : C(L.carrier, ℍ) :=
    ⟨fun z => Q • z.val, (continuous_const_smul Q).comp continuous_subtype_val⟩
  have hvp (z : L.carrier) : pQ (v z) = M.halfPlaneCover z.val := by
    change M.halfPlaneCover (Q⁻¹ • (Q • z.val)) = _
    rw [inv_smul_smul]
  have hvU (z : L.carrier) : v z ∈ angularChartDomain pQ s 0 := by
    change pQ (v z) ∉ pQ '' closedCanonicalSlopeBand s
    rw [hvp]
    intro hz
    exact disjoint_left.mp hdis hz (haxis.symm ▸ ⟨z.val, z.property, rfl⟩)
  have hraw (z : L.carrier) : ∃ (i : AngularRawInverseIndex pQ m θ s t) (C : Deck),
      originalCuffLiftTraceMap r L haxis E z ∈ (T i).source ∧
      (fun w : L.carrier => T i (originalCuffLiftTraceMap r L haxis E w)) =ᶠ[𝓝 z]
        fun w => C • w.val := by
    obtain ⟨l, hvl, hl⟩ := (htop 0).2 (v z)
    let Lc := l.restrOpen (angularChartDomain pQ s 0) (htop 0).1
    have hLq : angularRawChartMap pQ m θ t 0 = (Lc : ℍ → S.carrier) := hl
    let i : AngularRawInverseIndex pQ m θ s t := ⟨0, ⟨Lc, hLq, inter_subset_right⟩⟩
    have hz : v z ∈ Lc.source := ⟨hvl, hvU z⟩
    have hpoint (w : L.carrier) : Lc (v w) = originalCuffLiftTraceMap r L haxis E w := by
      rw [← hLq]
      change m (pQ (v w)) = m (M.halfPlaneCover w.val)
      rw [hvp]
    refine ⟨i, Q, ?_, ?_⟩
    · rw [← hpoint z]
      exact Lc.map_source hz
    · have hnear := v.continuous.continuousAt.eventually (Lc.open_source.mem_nhds hz)
      filter_upwards [hnear] with w hw
      change Lc.symm (originalCuffLiftTraceMap r L haxis E w) = Q • w.val
      rw [← hpoint w, Lc.left_inv hw]
      rfl
  obtain ⟨u, hu, hsimple, _htrace, hprefix, hlength⟩ :=
    r.exists_simple_image_of_local_chart_realSL hr L haxis E hE T hSL hraw
  exact ⟨u, hu, hsimple, hprefix, hlength⟩

include hq hr hdisj hp hAΓ hcov hQA hF hU in
/-- Every actual geodesic in the full oriented raw marked free class of
a disjoint simple source geodesic has its same complete original length. -/
theorem originalDisjointGeodesic_length_eq_of_raw_angular
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface)
    (rTarget : OriginalClosedGeodesic N)
    (hfree : LiZhongQC.FreelyHomotopic
      ⟨m r.toLoop.1, r.toLoop.2.map m.continuous⟩ rTarget.toLoop) :
    rTarget.length = r.length := by
  let := S.toNative.compactSpace
  obtain ⟨u, hu, _hsimple, _hprefix, hlength⟩ :=
    originalDisjointGeodesic_exists_full_length_raw_image q r hq hr hdisj hp A Q s hs hAΓ
      hcov hQA S m F t hF hU N
  have hufree : LiZhongQC.FreelyHomotopic
      ⟨m r.toLoop.1, r.toLoop.2.map m.continuous⟩ u.toLoop := by
    apply LiZhongQC.s30b_fh_of_eq
    intro a
    exact (hu a).symm
  exact (congrArg Prod.snd (u.lengthTrace_eq_of_freelyHomotopic rTarget
    (LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_symm hufree) hfree))).symm.trans hlength

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
