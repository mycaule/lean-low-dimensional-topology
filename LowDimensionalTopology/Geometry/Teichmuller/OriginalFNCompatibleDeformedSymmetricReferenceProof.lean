/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalDeformedSmoothRepresentative
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalQuasiconformalSmoothing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticMarkedTransport
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnticonformalConjugation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealization
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceChangeDerivative

/-! An actual symmetric marked target is represented by a normalized
coefficient. The same marked analytic equivalence transports its complete
original pants realization and conjugates its actual reflection, retaining
every cuff and ordered complement component. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Surfaces.HandlePresentation GammaMeasurableBeltrami
open NormalizedCoefficientTransport TeichmullerSpace

/-- A symmetric actual marked target with its full original incidence and
marking-compatible transport. No normalized coefficient is prescribed. -/
def OriginalFNMarkedSymmetricReference
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D₀ : OriginalFNRealization M inc) : Prop :=
  ∃ (m : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D)
    (J : m.carrier ≃ₜ m.carrier),
    @LiZhongQC.IsAnticonformalInvolution m.carrier inferInstance
      m.surface.toRiemannAtlas.toChartedSpace J ∧
    (∀ j, J '' range (D.cuff j).curve = range (D.cuff j).curve) ∧
    (∀ a, J '' (D.component a).val = (D.component a).val)

/-- Conjugation carries the invariant actual set to its analytic image. -/
theorem originalFN_conjugate_invariant_image
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (J : X ≃ₜ X) (U : Set X) (hU : J '' U = U) :
    ((e.symm.trans J).trans e) '' (e '' U) = e '' U := by
  rw [image_image]
  change (fun x => e (J (e.symm (e x)))) '' U = e '' U
  simp only [e.symm_apply_apply]
  rw [← image_image, hU]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual symmetric marked reference has a normalized deformed
representative satisfying the complete original symmetric-reference
predicate, with a positive smooth marking in the specified QC class. -/
theorem originalFNCompatibleDeformedSymmetricReference_of_marked
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc)
    (hSym : OriginalFNMarkedSymmetricReference R D₀) :
    ∃ ν : Ball Γ,
      let Yν := deformedNativeSurface R hgenus hΓ hp ν
      let eν := deformedTargetMarking R hgenus hΓ hp ν
      ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface Yν.toRiemannSurface)
        (hF : PreservesComplexOrientation
          R.toRiemannAtlas Yν.toRiemannAtlas F.toHomeomorph),
        ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
          (ContinuousMap.ofClass eν) ∧
        let mν : MarkedRiemannSurface.{0, 0} R :=
          { carrier := (deformedTargetSource R hgenus hΓ hp ν).carrier
            topology := inferInstance
            surface := Yν
            marking := F
            orientation_preserving := hF }
        ∃ (N : HyperbolicSurfaceModel Yν.toRiemannSurface)
          (D' : OriginalFNRealization N inc)
          (_transport : OriginalFNMarkedTransport D₀ mν D')
          (J : (deformedTargetSource R hgenus hΓ hp ν).carrier ≃ₜ
            (deformedTargetSource R hgenus hΓ hp ν).carrier),
          @LiZhongQC.IsAnticonformalInvolution
            (deformedTargetSource R hgenus hΓ hp ν).carrier inferInstance
            Yν.toRiemannAtlas.toChartedSpace J ∧
          (∀ j, J '' Set.range (D'.cuff j).curve = Set.range (D'.cuff j).curve) ∧
          (∀ a, J '' (D'.component a).val = (D'.component a).val) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨m, N₀, D, t, J, hJ, hJcuff, hJcomponent⟩ := hSym
  have hfree : LiZhongQC.ActsFreely Γ := LiZhongQC.s27g_actsFreely hp
  obtain ⟨ν, hν⟩ := coefficientProjectionBall_surjective R hg hgenus hΓ hfree hp (mk m)
  let Y := deformedNativeSurface R hgenus hΓ hp ν
  let := Y.toRiemannAtlas.toChartedSpace
  let eY := deformedTargetMarking R hgenus hΓ hp ν
  obtain ⟨K, hK⟩ := deformedTargetMarking_nativeQC R hp hgenus hΓ ν
  obtain ⟨F, hF, hhom, _hbound⟩ :=
    quasiconformalSmoothing_proved R Y eY K hK.1 hK 1 zero_lt_one
  let mν : MarkedRiemannSurface.{0, 0} R :=
    { carrier := (deformedTargetSource R hgenus hΓ hp ν).carrier
      topology := inferInstance
      surface := Y
      marking := F
      orientation_preserving := hF }
  have hmν : coefficientProjectionBall R hg hgenus
      hΓ hfree hp ν = mk mν :=
    coefficientProjectionBall_eq_mk_deformed R hp hg hgenus hΓ hfree ν F hF hhom
  obtain ⟨e, he, hmark⟩ := (mk_eq_mk_iff m mν).mp (hν.symm.trans hmν)
  obtain ⟨N, _hN⟩ := exists_hyperbolicSurfaceModel_of_uniformization Y.toRiemannSurface
    (deformedNativeSurface_uniformization R hgenus hΓ hp ν)
  obtain ⟨C⟩ := D.exists_analytic_construction N e he
  let Jν := (e.symm.trans J).trans e
  refine ⟨ν, F, hF, hhom, N, C.realization,
    OriginalFNAnalyticConstruction.markedTransport t C hmark, Jν, ?_, ?_, ?_⟩
  · exact isAnticonformalInvolution_conjugate
      m.surface.toRiemannAtlas Y.toRiemannAtlas e he J hJ
  · intro j
    have htrace : range (C.realization.cuff j).curve = e '' range (D.cuff j).curve := by
      rw [show ((C.realization.cuff j).curve : ℝ → mν.carrier) = e ∘ (D.cuff j).curve
        from funext (C.cuff_curve j), range_comp]
    rw [htrace]
    exact originalFN_conjugate_invariant_image e J _ (hJcuff j)
  · intro a
    rw [C.component_image a]
    exact originalFN_conjugate_invariant_image e J _ (hJcomponent a)

end LowDimensionalTopology.Geometry.Teichmuller
