/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedCircleCyclicAnnulus
public import LowDimensionalTopology.Geometry.Surfaces.Euclidean.ClosedCirclePeriodicAnnulus
public import LowDimensionalTopology.Geometry.Surfaces.Covering.SphereUniversalDeck
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannSphereTopology

/-! The exact parametrized Jordan collar theorem for closed Riemann
surfaces, with no genus, smoothness or free-class restriction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

open scoped OnePoint
open OnePoint

private theorem sphere_circle_omits_point (u : Circle → OnePoint ℂ) (hu : IsEmbedding u) :
    ∃ z, z ∉ range u := by
  by_contra! h
  let E := hu.toHomeomorphOfSurjective (fun z => h z)
  let := riemannSphere_simplyConnected
  let := sphereRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Circle := E.symm.locallyPathConnectedSpace
  let : SimplyConnectedSpace Circle := E.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨F, ⟨hF, hpF⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨id, continuous_id⟩ (Circle.exp 0) (0 : ℝ) rfl
  have hleft : (F ∘ Circle.exp : ℝ → ℝ) = id :=
    Circle.isCoveringMap_exp.eq_of_comp_eq
      (F.continuous.comp Circle.isCoveringMap_exp.continuous)
      continuous_id (by funext z; exact congrFun hpF (Circle.exp z)) 0 hF
  have hi : Function.Injective Circle.exp :=
    Function.LeftInverse.injective (g := F) (fun z => congrFun hleft z)
  exact Real.two_pi_pos.ne' (hi (by simp))

private theorem sphere_moving_to_infty (z : OnePoint ℂ) :
    ∃ E : OnePoint ℂ ≃ₜ OnePoint ℂ, E z = ∞ := by
  induction z using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl⟩
  | coe a =>
    refine ⟨(Homeomorph.addRight (-a)).onePointCongr.trans sphereReciprocalHomeomorph, ?_⟩
    change sphereReciprocal ↑(a + -a) = ∞
    exact (sphereReciprocal_eq_infty_iff _).mpr (by simp)

variable {X : Type} [TopologicalSpace X]

private theorem hasClosedCircleAnnulus_of_sphere [T2Space X]
    (E : X ≃ₜ OnePoint ℂ) {c : Circle → X} (hc : IsEmbedding c) :
    HasClosedCircleAnnulus c := by
  obtain ⟨z, hz⟩ := sphere_circle_omits_point (E ∘ c) (E.isEmbedding.comp hc)
  obtain ⟨L, hL⟩ := sphere_moving_to_infty z
  let H := E.trans L
  have hmem (t : Circle) : H (c t) ∈ range ((↑) : ℂ → OnePoint ℂ) := by
    rw [← OnePoint.compl_infty]
    intro h
    exact hz ⟨t, L.injective (h.trans hL.symm)⟩
  choose u hu using hmem
  have huc : Continuous u :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
      (show Continuous (((↑) : ℂ → OnePoint ℂ) ∘ u) by
        rw [show ((↑) : ℂ → OnePoint ℂ) ∘ u = H ∘ c from funext hu]
        exact H.continuous.comp hc.continuous)
  exact exists_closed_annulus_of_planar_lift hc (H.symm ∘ ((↑) : ℂ → OnePoint ℂ))
    (H.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).isLocalHomeomorph
    id IsOpenEmbedding.id u huc
    (fun t => (congrArg H.symm (hu t)).trans (H.symm_apply_apply _))

/-- Every Jordan circle on a compact Riemann surface admits an actual
closed annular neighbourhood with open interior and the given core map. -/
theorem ClosedRiemannSurface.hasClosedCircleAnnulus (R : ClosedRiemannSurface X)
    {c : Circle → X} (hc : IsEmbedding c) : HasClosedCircleAnnulus c := by
  let := R.compactSpace
  let := R.t2Space
  obtain ⟨C⟩ := riemannSurface_nonempty_universalCover R.toRiemannSurface
  rcases C.uniformization with h | h | h
  · obtain ⟨H, hInv, hD, hne, f, hf, hbij⟩ :=
      C.isHyperbolicType_of_conformallyEquivalent_disc h
    let M : HyperbolicSurfaceModel R.toRiemannSurface :=
      ⟨H, hInv, hD, hne, hf.toHomeomorph hbij, hf⟩
    exact M.hasClosedCircleAnnulus hc
  · let := C.topology
    obtain ⟨f, hf, hbij⟩ := h
    let E := hf.toHomeomorph hbij
    exact hasClosedCircleAnnulus_of_plane_cover R.toRiemannSurface
      (C.projection ∘ E.symm) (C.covering.comp_homeomorph E.symm)
      (C.surjective.comp E.symm.surjective)
      (C.analytic_projection.comp (hf.inverse_analytic hbij)) hc
  · obtain ⟨f, hf, hbij⟩ := C.conformallyEquivalent_sphere_of_sphere_model h
    exact hasClosedCircleAnnulus_of_sphere (hf.toHomeomorph hbij) hc


end LowDimensionalTopology.Geometry.Surfaces
