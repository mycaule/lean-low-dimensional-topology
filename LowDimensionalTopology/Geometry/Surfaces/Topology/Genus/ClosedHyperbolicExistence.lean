/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.ClosedExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.QuotientMetric

/-! An actual hyperbolic model on a closed carrier excludes the two low
handle genera. The genus witness is produced for the unchanged carrier. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- On a simply connected original base, the specified model's actual
disc covering is injective. -/
theorem HyperbolicSurfaceModel.discCover_injective_of_simplyConnected
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R) :
    Function.Injective M.discCover := by
  let := discRiemannSurface_simplyConnected
  let : LocallyPathConnectedSpace X := R.toRiemannAtlas.locallyPathConnectedSpace
  let c : extendedUnitDisc := Classical.choice inferInstance
  obtain ⟨F, ⟨hFc, hpF⟩, _⟩ := M.discCover_covering.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) (M.discCover c) c rfl
  have hFp : (F : X → extendedUnitDisc) ∘ M.discCover = id := by
    apply M.discCover_covering.eq_of_comp_eq
      (F.continuous.comp M.discCover_covering.continuous) continuous_id
    · funext y
      exact congrFun hpF (M.discCover y)
    · exact hFc
  intro a b hab
  have ha := congrFun hFp a
  have hb := congrFun hFp b
  change F (M.discCover a) = a at ha
  change F (M.discCover b) = b at hb
  exact ha.symm.trans ((congrArg F hab).trans hb)

/-- A compact original hyperbolic surface cannot be simply connected:
its actual analytic disc cover would be a conformal equivalence. -/
theorem HyperbolicSurfaceModel.not_simplyConnected_of_compact
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R) :
    ¬SimplyConnectedSpace X := by
  intro hSC
  let := hSC
  have h : RiemannConformallyEquivalent discRiemannSurface R :=
    ⟨M.discCover, M.discCover_analytic,
      M.discCover_injective_of_simplyConnected, M.discCover_surjective⟩
  exact RiemannConformallyEquivalent.not_disc_of_compact R h.symm

/-- Any native handle genus on the original closed hyperbolic carrier
is at least two. This uses the actual given hyperbolic model. -/
theorem ClosedRiemannSurface.hasGenus_ge_two_of_model
    {X : Type*} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) : 2 ≤ g := by
  let := R.compactSpace
  by_contra hg
  have hsmall : g = 0 ∨ g = 1 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨e⟩ := hasTopologicalGenus_zero_iff.mp hgenus
    let E : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
    let := riemannSphere_simplyConnected
    exact M.not_simplyConnected_of_compact
      (e.trans E.symm).toHomotopyEquiv.simplyConnectedSpace
  · obtain ⟨e⟩ := hasTopologicalGenus_one_iff.mp hgenus
    exact riemannSurface_not_hyperbolicType_of_homeomorphic_torus
      R.toRiemannSurface e ((isHyperbolicType_iff_nonempty_model _).mpr ⟨M⟩)

/-- The original closed Riemann surface with a specified actual
hyperbolic model has a native genus witness at least two, in every universe. -/
theorem ClosedRiemannSurface.exists_hasGenus_ge_two_of_model
    {X : Type*} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ g : ℕ, 2 ≤ g ∧ R.HasGenus g := by
  obtain ⟨g, hgenus⟩ := R.exists_hasGenus
  exact ⟨g, R.hasGenus_ge_two_of_model hgenus M, hgenus⟩

end LowDimensionalTopology.Geometry.Surfaces
