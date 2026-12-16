module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.EmbeddedDeltaCollar
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.CanonicalRegion.CollarWidth
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCyclicAnnulus
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCyclicTube
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCollarDisjoint

/-!
# Original intrinsic collars and disjoint geodesic families

Each single-traversal original geodesic supplies its actual full-period deck
element, complete cyclic cylinder, simple core, normalized annulus coordinate,
and same-width intrinsic tube isomorphism. The canonical-region separation
then applies to the entire finite or infinite original disjoint family.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius

/-- Every original simple closed geodesic has the prescribed intrinsic collar
in its actual complete full-period cyclic cylinder. -/
theorem OriginalClosedGeodesic.admitsEmbeddedCollar_collarHalfWidth
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    q.AdmitsEmbeddedDeltaCollar (collarHalfWidth q.length.toReal) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, ht, hAΓ, hcov, _hs, hfiber⟩ :=
    q.exists_canonical_collar_fibers_of_circle_injective hp hq
  let f : M.group := ⟨cayleyMobius * realSLMobius A * cayleyMobius⁻¹,
    M.cayley_conjugate_mem_group_of_deck A
      (fun z => LiZhongQC.s30a_p_smul hp hAΓ z)⟩
  have hfh : MobiusHyperbolic f.val :=
    mobiusHyperbolic_conjugation_forward (realSLMobius A) cayleyMobius
      ((realSLMobius_hyperbolic_iff A hA).mpr ht)
  obtain ⟨core, hcore, hperiod, hinj, hlen⟩ :=
    q.exists_cyclic_core_of_covers hp A hAΓ hA ht hcov f rfl
  obtain ⟨hmod, hr, a, ha⟩ := q.cyclic_annulus_of_covers hp A hAΓ hA ht hcov f rfl
  obtain ⟨E, hE, htrace, hlength⟩ :=
    q.cyclic_tube_homeomorph_of_covers hp A hAΓ hA ht hcov hfiber f rfl core hcore hlen
  exact ⟨hq, collarHalfWidth_pos q.length_toReal_pos, f, hfh,
    q.hasDiscPeriod_of_covers A hcov, core, hperiod, hinj, hlen, hmod, hr, a, ha,
    M.cyclicQuotientProjection f, M.cyclicQuotientProjection_covering f,
    M.cyclicQuotientProjection_analytic f, (fun _ => rfl), E, hE, htrace, hlength⟩

/-- The full original family collar assertion, including complete-cylinder
models and disjointness of every prescribed open intrinsic tube. -/
theorem originalGeodesicCollarFamily
    {X : Type*} [TopologicalSpace X] (R : RiemannSurface X)
    (M : HyperbolicSurfaceModel R) :
    ∀ Γ : Set (OriginalClosedGeodesic M),
      (∀ q ∈ Γ, Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) →
      Γ.PairwiseDisjoint (fun q => Set.range q.curve) →
      (∀ q ∈ Γ, q.AdmitsEmbeddedDeltaCollar (collarHalfWidth q.length.toReal)) ∧
        Γ.PairwiseDisjoint (fun q => q.tubularNeighborhood (collarHalfWidth q.length.toReal)) := by
  intro S hsimple hdisj
  exact ⟨fun q hq => q.admitsEmbeddedCollar_collarHalfWidth (hsimple q hq),
    OriginalClosedGeodesic.pairwiseDisjoint_tubularNeighborhood_collarHalfWidth
      S hsimple hdisj⟩

end LowDimensionalTopology.Geometry.Surfaces
