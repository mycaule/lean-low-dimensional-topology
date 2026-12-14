module

public import LowDimensionalTopology.Geometry.Teichmuller.UniformizedSelfUnboundedPathOrbit
public import LowDimensionalTopology.Geometry.Teichmuller.UniformizedSelfInverseGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticPeriodicCircleOrbit
public import LowDimensionalTopology.Geometry.Surfaces.ReduciblePeriodicCircle
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.HandleGenusBridge

/-! Genuine positive self-Teichmüller stretches preserve no essential multicurve class. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- A nontrivial normalized self-Teichmüller map is irreducible on the
same actual compact surface. The contradiction uses the periodic curve's
native quadratic geodesic and its bounded two-sided length orbit. -/
theorem selfTeichmuller_not_isReducible
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {f : X ≃ₜ X} {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f (q : X → ℂ → ℂ)
        ((((1 + k) / (1 - k) : ℝ) : ℂ) • (q : X → ℂ → ℂ)) k)
    (hk : 0 < k) : ¬ IsReducible f := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  intro hred
  have hq : q ≠ 0 := fun he => hf.initial_ne (congrArg Subtype.val he)
  obtain ⟨c, n, hn, hc⟩ := exists_periodic_essential_circle_of_isReducible f f hred
    (ContinuousMap.Homotopic.refl _)
  obtain ⟨Γ, p, _, _, hp⟩ := s22hg_exists_fuchsian_uniformization hg (R.hasSourceGenus hgenus)
  obtain ⟨z, hz⟩ := hp.2.2.1 (f (p UpperHalfPlane.I))
  obtain ⟨F, hF, _⟩ := exists_lift hp hp f UpperHalfPlane.I z hz
  obtain ⟨a, b, γ, _, _, hpos, C, hC, hbound⟩ :=
    native_quadratic_bounded_orbit_of_periodic_circle R q hq hp f F hF
      (isPhiGeodesicRS_uniformizedTeichmuller_self_zpow R q hq hf hp F hF) c n hn hc
  exact uniformizedSelfTeichmuller_no_bounded_path_orbit R q hf hk hp F hF γ hpos C hC hbound

end LowDimensionalTopology.Geometry.Teichmuller
