/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalModelRigidity
public import LowDimensionalTopology.Geometry.Teichmuller.MappingClassGroup

/-! The endpoint sign is fixed by the original reference and prescribed
polygon, independently of the actual marked target. Positive models move
through the original smooth positive change of marking, with every ordered
polygon slot retained. This does not identify generators at distinct points.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m n : MarkedRiemannSurface.{0, 0} R}

/-- A positive normalized model at any actual marked point supplies such a
model at every other point of the same original marked-surface space. -/
theorem NormalizedCanonicalFuchsianModel.nonempty_at_other_marked_target
    (P : NormalizedCanonicalFuchsianModel hg e m) (n : MarkedRiemannSurface.{0, 0} R) :
    Nonempty (NormalizedCanonicalFuchsianModel hg e n) := by
  let em := m.marking.toHomeomorph.symm.trans e
  let mn : MarkedRiemannSurface.{0, 0} m.surface := {
    carrier := n.carrier
    topology := n.topology
    surface := n.surface
    marking := m.marking.symm.trans n.marking
    orientation_preserving := n.orientation_preserving.comp
      (PreservesComplexOrientation.homeomorph_symm m.marking.toHomeomorph m.orientation_preserving)
      m.marking.toHomeomorph.symm.continuous }
  let P₀ : NormalizedCanonicalFuchsianModel hg em (MarkedRiemannSurface.refl m.surface) := {
    model := P.model
    liftBase := P.liftBase
    liftBase_proj := P.liftBase_proj
    matrices := P.matrices
    represents := P.represents
    alpha_attracting := P.alpha_attracting
    beta_attracting_repelling := P.beta_attracting_repelling }
  obtain ⟨Q⟩ := P₀.nonempty_at_marked_target mn
  have he : mn.marking.toHomeomorph.symm.trans em = n.marking.toHomeomorph.symm.trans e := by
    ext x
    change e (m.marking.toHomeomorph.symm
      (m.marking.toHomeomorph (n.marking.toHomeomorph.symm x))) =
        e (n.marking.toHomeomorph.symm x)
    rw [m.marking.toHomeomorph.symm_apply_apply]
  have hb : Q.model.halfPlaneCover Q.liftBase =
      (n.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val := by
    rw [← he]
    exact Q.liftBase_proj
  have hrep (d : Edge g) (z : ℍ) : Q.matrices d • z =
      Q.model.markedPolygonEndpointDeck (n.marking.toHomeomorph.symm.trans e)
        Q.liftBase hb d • z := by
    simpa only [he] using Q.represents d z
  exact ⟨{
    model := Q.model
    liftBase := Q.liftBase
    liftBase_proj := hb
    matrices := Q.matrices
    represents := hrep
    alpha_attracting := Q.alpha_attracting
    beta_attracting_repelling := Q.beta_attracting_repelling }⟩

namespace SignedCanonicalFuchsianModel

/-- The endpoint sign is the same at all original marked targets for fixed
reference and polygon, without requiring marked equivalence. -/
theorem sign_eq_of_marked_targets
    (P : SignedCanonicalFuchsianModel hg e m) (Q : SignedCanonicalFuchsianModel hg e n) :
    P.sign = Q.sign := by
  have hh : 0 < P.sign ↔ 0 < Q.sign := by
    constructor
    · intro hp
      obtain ⟨A⟩ := P.normalized_nonempty_iff_positive.mpr hp
      exact Q.normalized_nonempty_iff_positive.mp (A.nonempty_at_other_marked_target n)
    · intro hq
      obtain ⟨A⟩ := Q.normalized_nonempty_iff_positive.mpr hq
      exact P.normalized_nonempty_iff_positive.mp (A.nonempty_at_other_marked_target m)
  rcases P.sign_eq with hp | hp <;> rcases Q.sign_eq with hq | hq
  · exact hp.trans hq.symm
  · have hc := hh.mp (by rw [hp]; norm_num)
    rw [hq] at hc
    norm_num at hc
  · have hc := hh.mpr (by rw [hq]; norm_num)
    rw [hp] at hc
    norm_num at hc
  · exact hp.trans hq.symm

end SignedCanonicalFuchsianModel
end LowDimensionalTopology.Geometry.Teichmuller
