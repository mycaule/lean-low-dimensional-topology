/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the existing credited Wu Xiaobin LiZhongQC realization APIs,
Apache-2.0; see THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularDisjointGeodesicLengths
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSignedAngularMarkedPath
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSignedAngularQCRealization
public import LowDimensionalTopology.Geometry.Teichmuller.QCMarkingSameTargetRepresentative
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedTransportComposition
public import LowDimensionalTopology.Geometry.Teichmuller.GeneralQCClosedCompatibility
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedNativeTarget

/-! The full length preservation for disjoint curves depends only on the
original marked class of the raw angular coefficient. It therefore applies
to every actual native representative selected along that same path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Surfaces.HandlePresentation
local notation "Deck" => SL(2, ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- Any actual native representative of the prescribed raw angular
coefficient retains the full marked length of every disjoint simple
original geodesic. The raw target and its whole native image are built. -/
theorem originalDisjointGeodesic_marked_length_of_raw_coefficient
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (hdis : Disjoint (range q.curve) (range r.curve))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (t : ℝ) :
    let := R.toRiemannAtlas.toChartedSpace
    ∀ (μ : LiZhongQC.MarkedRS X) (n : MarkedRiemannSurface.{0, 0} R),
      Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) μ =
        TeichmullerSpace.toSource R (TeichmullerSpace.mk n) →
      (LiZhongQC.s27u_liftCoeff (LiZhongQC.adjustProjection M.halfPlaneCover Q) μ.marking =ᵐ[
        volume.restrict LiZhongQC.upperHalf]
          rightCosetCoefficientSum (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) →
      markedGeodesicLength R (Nat.succ_le_of_lt hg) hR r.toLoop (TeichmullerSpace.mk n) =
        r.length.toReal := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  dsimp only
  intro μ n hclass hcoeff
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  let θ := canonicalBandWidth s hs
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ := LiZhongQC.adjustProjection_isUniformization hp Q
  let : Countable ΓQ :=
    (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hpQ)).to_subtype
  have hsep := originalCuff_angular_one_support_of_covers q hq hp A Q s hs hAΓ hcov hQA
  obtain ⟨μ', F, hMF⟩ := exists_actual_angular_marked_family R hpQ θ s hsep
  obtain ⟨γ, _hγzero, hγclass⟩ := exists_angular_native_class_path R hg hR hpQ θ s hsep
  have hrawclass : Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) μ =
      Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (μ' t) :=
    (hγclass t μ hcoeff).trans (hγclass t (μ' t) (hMF t).2.2.2).symm
  obtain ⟨Fs, hFs, hhom, hsame⟩ := exists_same_target_native_marking R hg hR (μ' t)
  let n' := MarkedRiemannSurface.ofSourceRepresentative (R := R) (μ' t) Fs hFs
  have hnn : TeichmullerSpace.mk n = TeichmullerSpace.mk n' := by
    apply TeichmullerSpace.toSource_injective R
    exact hclass.symm.trans (hrawclass.trans hsame.symm)
  obtain ⟨N, _hN⟩ := exists_hyperbolicSurfaceModel_of_uniformization
    (μ' t).X.toNative.toRiemannSurface
    (NormalizedCoefficientTransport.source_uniformization_toNative (μ' t).X (hMF t).2.1)
  obtain ⟨u, hu, _hsimple, _hprefix, hlength⟩ :=
    originalDisjointGeodesic_exists_full_length_raw_image q r hq hr hdis hp A Q s hs hAΓ hcov hQA
      (μ' t).X (μ' t).marking (F t) t (hMF t).1 (hMF t).2.1 N
  have hufree : LiZhongQC.FreelyHomotopic
      ⟨(μ' t).marking r.toLoop.1, r.toLoop.2.map (μ' t).marking.continuous⟩ u.toLoop := by
    apply LiZhongQC.s30b_fh_of_eq
    intro a
    exact (hu a).symm
  have hfree : LiZhongQC.FreelyHomotopic
      ⟨n'.markingMap r.toLoop.1, r.toLoop.2.map n'.markingMap.continuous⟩ u.toLoop :=
    LiZhongQC.s30b_fh_trans
      (LiZhongQC.s30b_fh_symm (LiZhongQC.s30b_fh_of_homotopic hhom r.toLoop)) hufree
  rw [hnn, markedGeodesicLength_mk_eq R (Nat.succ_le_of_lt hg) hR r.toLoop n' N u hfree,
    hlength]

end AngularTwist

open Surfaces

/-- Composed actual smooth markings measure the same full free class
after transporting its original loop to the intermediate reference. -/
theorem markedGeodesicLength_composed_of_freelyHomotopic
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (m : MarkedRiemannSurface.{0, 0} R) (hS : m.surface.HasGenus g)
    (α : LiZhongQC.Loop X) (β : LiZhongQC.Loop m.carrier)
    (hfree : LiZhongQC.FreelyHomotopic
      ⟨m.markingMap α.1, α.2.map m.markingMap.continuous⟩ β)
    (n : MarkedRiemannSurface.{0, 0} m.surface) :
    markedGeodesicLength R hg hR α (TeichmullerSpace.mk (originalFNComposedMarkedSurface m n)) =
      markedGeodesicLength m.surface hg hS β (TeichmullerSpace.mk n) := by
  let P := (originalFNComposedMarkedSurface m n).geodesicLengthModel R hg hR
  let Q := n.geodesicLengthModel m.surface hg hS
  have he := freeLength_eq_of_analyticHomeomorph n.surface.toRiemannSurface n.surface.toRiemannSurface
    P Q (Homeomorph.refl _) (RiemannAnalyticMap.id _)
    ⟨n.markingMap (m.markingMap α.1), (α.2.map m.markingMap.continuous).map n.markingMap.continuous⟩
  have hf := LiZhongQC.s30b_fhl_congr Q.halfPlaneCover
    (LiZhongQC.s30b_fh_map n.markingMap.continuous hfree)
  exact congrArg ENNReal.toReal (he.symm.trans hf)

end LowDimensionalTopology.Geometry.Teichmuller
