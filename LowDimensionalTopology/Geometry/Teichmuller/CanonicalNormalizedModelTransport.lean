/-
Uses the normalized uniformization transport of Wu Xiaobin's
Li-Zhong-QC-formalization, commit
1c0d5473c020b66ed5106331a38a61536760b9b2 (Apache-2.0), through the
retained public API. See THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.UniformizationExactModel
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalDynamicTransport
public import LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel

/-!
# Transport of a given normalized reference model

The actual positive smooth marking transports the reference cover to the
original target. The same ordered endpoint decks retain their normalized
dynamic labels. Existence at the reference is the entire remaining
availability obligation for the fixed polygon marking.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}

/-- A given normalized reference model transports to every actual native
marked target, preserving the prescribed ordered polygon generators. -/
theorem NormalizedCanonicalFuchsianModel.nonempty_at_marked_target
    (P : NormalizedCanonicalFuchsianModel hg e (MarkedRiemannSurface.refl R))
    (m : MarkedRiemannSurface.{0, 0} R) :
    Nonempty (NormalizedCanonicalFuchsianModel hg e m) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.compactSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.isManifold
  let := m.surface.compactSpace
  let := (MarkedRiemannSurface.refl R).surface.toRiemannAtlas.toChartedSpace
  let := (MarkedRiemannSurface.refl R).surface.toRiemannAtlas.isManifold
  obtain ⟨Γ₀, _hΓ₀, hp₀⟩ := P.model.exists_halfPlaneCover_uniformization
  have hf := m.marking.isQCRS_of_compact m.orientation_preserving
  obtain ⟨F, _hF, hp, hnormalized, _hreal, _hcoeff⟩ :=
    LiZhongQC.s27u_uniformization_transport hp₀ m.marking.toHomeomorph hf
  obtain ⟨N, hN⟩ := exists_hyperbolicSurfaceModel_of_uniformization
    m.surface.toRiemannSurface hp
  have hpN : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup Γ₀ F)
      N.halfPlaneCover := by
    rw [hN]
    exact hp
  let b : ℍ := F P.liftBase
  have hb : N.halfPlaneCover b =
      (m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val := by
    rw [hN]
    change m.marking.toHomeomorph
      (P.model.halfPlaneCover (F.symm (F P.liftBase))) =
        (m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val
    rw [F.symm_apply_apply, P.liftBase_proj]
    rfl
  have hFlift : LiZhongQC.IsLift P.model.halfPlaneCover N.halfPlaneCover
      m.marking.toHomeomorph F := by
    intro z
    rw [hN]
    exact hnormalized.1 z
  have hrep (d : Edge g) :
      ∃ A ∈ LiZhongQC.s27u_conjGroup Γ₀ F, ∀ z : ℍ, A • z =
        N.markedPolygonEndpointDeck (m.marking.toHomeomorph.symm.trans e) b hb d • z :=
    exists_uniformization_matrix_representative hpN
      (N.markedPolygonEndpointDeck (m.marking.toHomeomorph.symm.trans e) b hb d) b
  choose A hA hacts using hrep
  have hintertwine (d : Edge g) (z : ℍ) :
      F (P.matrices d • z) = A d • F z := by
    rw [P.represents d z, hacts d (F z)]
    exact ((MarkedRiemannSurface.refl R).markedPolygonEndpointDeck_intertwines_lift
      m P.model N e P.liftBase b P.liftBase_proj hb F hFlift rfl d z).symm
  obtain ⟨hc0, hc1, hcinf⟩ := LiZhongQC.s27l_mem_closure_01inf
  have hα := compact_deck_intertwiner_attracting hpN
    (P.matrices (finalHandle hg, 0)) (A (finalHandle hg, 0)) (hA _)
    F _ hnormalized.2.1 (hintertwine (finalHandle hg, 0)) hc1 P.alpha_attracting
  rw [hnormalized.2.2.2.1] at hα
  have hβ := compact_deck_intertwiner_attracting_repelling hpN
    (P.matrices (finalHandle hg, 1)) (A (finalHandle hg, 1)) (hA _)
    F _ hnormalized.2.1 (hintertwine (finalHandle hg, 1)) hcinf hc0
    P.beta_attracting_repelling
  rw [hnormalized.2.2.2.2, hnormalized.2.2.1] at hβ
  exact ⟨{
    model := N
    liftBase := b
    liftBase_proj := hb
    matrices := A
    represents := hacts
    alpha_attracting := hα
    beta_attracting_repelling := hβ }⟩

/-- Availability for all native marked targets is equivalent to existence
of one normalized model at the reference, for the same ordered marking. -/
theorem canonicalNormalizedModelsAvailable_iff_reference
    (R : ClosedRiemannSurface X) (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g) :
    (∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m)) ↔
      Nonempty (NormalizedCanonicalFuchsianModel hg e (MarkedRiemannSurface.refl R)) := by
  constructor
  · intro h
    exact h (MarkedRiemannSurface.refl R)
  · rintro ⟨P⟩ m
    exact P.nonempty_at_marked_target m

end LowDimensionalTopology.Geometry.Teichmuller
