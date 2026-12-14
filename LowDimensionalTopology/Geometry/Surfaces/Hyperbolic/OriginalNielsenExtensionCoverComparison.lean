module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtensionInteriorComparison
public import LowDimensionalTopology.Geometry.Hyperbolic.Covering.UniformCharts
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.LocalIsometryClassification

/-!
# Actual lifted retraction comparisons and their deck homomorphisms

Retraction through the common original surface gives a global continuous map
between the two different extensions. Its lift is equivariant for a genuine
homomorphism of their actual universal-cover deck groups. This does not claim
that the lift is a global analytic disc automorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

open Set
open scoped UpperHalfPlane

section DeckTransport

variable {P Q X Y : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace Y] [PreconnectedSpace P]
  [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q]
  {p : P → X} {q : Q → Y}
  (hq : IsCoveringMap q) (f : X → Y) (F : C(P, Q))
  (hF : ∀ z, q (F z) = f (p z)) (a : P)

include hq f hF a

/-- A genuine continuous lift intertwines each source deck map with exactly
one target deck map. No identification of the two base spaces is used. -/
theorem covering_lift_existsUnique_deck_intertwiner (g : deck p) :
    ∃! h : deck q, ∀ z, F (g • z) = h • F z := by
  have hab : q (F a) = q (F (g • a)) := by
    rw [hF, hF, deck.proj_smul g a]
  obtain ⟨h, hh, hu⟩ := covering_existsUnique_deck_map hq (F a) (F (g • a)) hab
  have hrel : (F ∘ g.val : P → Q) = h.val ∘ F := by
    apply hq.eq_of_comp_eq (F.continuous.comp g.val.continuous)
      (h.val.continuous.comp F.continuous) ?_ a hh.symm
    funext z
    change q (F (g • z)) = q (h • F z)
    rw [deck.proj_smul h (F z), hF, hF, deck.proj_smul g z]
  refine ⟨h, fun z => congrFun hrel z, ?_⟩
  intro k hk
  exact hu k (hk a).symm

/-- The deck map determined by an actual lift and one anchor. -/
def coveringLiftDeck (g : deck p) : deck q :=
  (covering_lift_existsUnique_deck_intertwiner hq f F hF a g).exists.choose

theorem coveringLiftDeck_intertwines (g : deck p) (z : P) :
    F (g • z) = coveringLiftDeck hq f F hF a g • F z :=
  (covering_lift_existsUnique_deck_intertwiner hq f F hF a g).exists.choose_spec z

/-- Monodromy of the actual lift is a group homomorphism, rather than an
arbitrary family of deck transformations chosen separately. -/
def coveringLiftDeckHom : deck p →* deck q where
  toFun := coveringLiftDeck hq f F hF a
  map_one' := by
    apply (covering_lift_existsUnique_deck_intertwiner hq f F hF a 1).unique
    · exact coveringLiftDeck_intertwines hq f F hF a 1
    · intro z
      simp only [one_smul]
  map_mul' g h := by
    apply (covering_lift_existsUnique_deck_intertwiner hq f F hF a (g * h)).unique
    · exact coveringLiftDeck_intertwines hq f F hF a (g * h)
    · intro z
      rw [mul_smul, coveringLiftDeck_intertwines hq f F hF a g,
        coveringLiftDeck_intertwines hq f F hF a h, mul_smul]

end DeckTransport

variable {S Y Z : Type} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {input : OriginalBorderedHyperbolicInput U A}
  {RY : RiemannSurface Y} {RZ : RiemannSurface Z}
  {M : HyperbolicSurfaceModel RY} {N : HyperbolicSurfaceModel RZ}
  (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N)

/-- The actual global retraction comparison lifts between the two actual
disc covers, together with its full deck-group equivariance. -/
theorem OriginalNielsenExtension.exists_retractionMap_disc_lift
    (a : Hyperbolic.extendedUnitDisc) :
    ∃ F : C(Hyperbolic.extendedUnitDisc, Hyperbolic.extendedUnitDisc),
      (∀ z, N.discCover (F z) = D.retractionMap E (M.discCover z)) ∧
      ∃ φ : deck M.discCover →* deck N.discCover,
        ∀ g z, F (g • z) = φ g • F z := by
  let : SimplyConnectedSpace Hyperbolic.extendedUnitDisc := discRiemannSurface_simplyConnected
  let : LocallyPathConnectedSpace Hyperbolic.extendedUnitDisc :=
    discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  let f : C(Hyperbolic.extendedUnitDisc, Z) :=
    (D.retractionMap E).comp ⟨M.discCover, M.discCover_covering.continuous⟩
  obtain ⟨b, hb⟩ := N.discCover_surjective (f a)
  obtain ⟨F, ⟨_hFa, hproj⟩, _hunique⟩ :=
    N.discCover_covering.existsUnique_continuousMap_lifts f a b hb
  have hF (z : Hyperbolic.extendedUnitDisc) :
      N.discCover (F z) = D.retractionMap E (M.discCover z) := congrFun hproj z
  refine ⟨F, hF, coveringLiftDeckHom N.discCover_covering (D.retractionMap E) F hF a, ?_⟩
  exact coveringLiftDeck_intertwines N.discCover_covering (D.retractionMap E) F hF a

/-- A continuous lift of the actual retraction comparison preserves genuine
hyperbolic distances on a neighbourhood of every lifted original interior point. -/
theorem OriginalNielsenExtension.retractionMap_halfPlane_lift_locally_isometric
    (F : C(ℍ, ℍ))
    (hF : ∀ z, N.halfPlaneCover (F z) = D.retractionMap E (M.halfPlaneCover z))
    (a : ℍ) (ha : M.halfPlaneCover a ∈ D.interiorOpen) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r,
      dist (F x) (F y) = dist x y := by
  obtain ⟨rM, hrM, hM⟩ := M.exists_halfPlaneCover_isometryOn_ball a
  obtain ⟨rN, hrN, hN⟩ := N.exists_halfPlaneCover_isometryOn_ball (F a)
  let V := Metric.ball a rM ∩ F ⁻¹' Metric.ball (F a) rN ∩
    M.halfPlaneCover ⁻¹' (D.interiorOpen : Set Y)
  have hV : IsOpen V :=
    (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage F.continuous)).inter
      (D.interiorOpen.isOpen.preimage M.halfPlaneCover_covering.continuous)
  have haV : a ∈ V := ⟨⟨Metric.mem_ball_self hrM, Metric.mem_ball_self hrN⟩, ha⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds haV)
  refine ⟨r, hr, ?_⟩
  intro x hx y hy
  have hxV := hball hx
  have hyV := hball hy
  calc
    dist (F x) (F y) = N.distance (N.halfPlaneCover (F x)) (N.halfPlaneCover (F y)) :=
      (hN (F x) hxV.1.2 (F y) hyV.1.2).symm
    _ = N.distance (D.retractionMap E (M.halfPlaneCover x))
        (D.retractionMap E (M.halfPlaneCover y)) := by rw [hF, hF]
    _ = M.distance (M.halfPlaneCover x) (M.halfPlaneCover y) :=
      D.retractionMap_distance E ⟨_, hxV.2⟩ ⟨_, hyV.2⟩
    _ = dist x y := hM x hxV.1.1 y hyV.1.1

/-- The original data produce the continuous half-plane lift, its actual
deck homomorphism and its metric-preserving germs on the original interior. -/
theorem OriginalNielsenExtension.exists_retractionMap_halfPlane_lift
    (a : ℍ) :
    ∃ F : C(ℍ, ℍ),
      (∀ z, N.halfPlaneCover (F z) = D.retractionMap E (M.halfPlaneCover z)) ∧
      (∀ z, M.halfPlaneCover z ∈ D.interiorOpen →
        ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r,
          dist (F x) (F y) = dist x y) ∧
      ∃ φ : deck M.halfPlaneCover →* deck N.halfPlaneCover,
        ∀ g z, F (g • z) = φ g • F z := by
  let : SimplyConnectedSpace ℍ := Hyperbolic.hyperbolicPlane_simplyConnectedSpace
  let : LocallyPathConnectedSpace ℍ := (RiemannAtlas.ofManifold ℍ).locallyPathConnectedSpace
  let f : C(ℍ, Z) :=
    (D.retractionMap E).comp ⟨M.halfPlaneCover, M.halfPlaneCover_covering.continuous⟩
  obtain ⟨b, hb⟩ := N.halfPlaneCover_surjective (f a)
  obtain ⟨F, ⟨_hFa, hproj⟩, _hunique⟩ :=
    N.halfPlaneCover_covering.existsUnique_continuousMap_lifts f a b hb
  have hF (z : ℍ) :
      N.halfPlaneCover (F z) = D.retractionMap E (M.halfPlaneCover z) := congrFun hproj z
  refine ⟨F, hF, D.retractionMap_halfPlane_lift_locally_isometric E F hF,
    coveringLiftDeckHom N.halfPlaneCover_covering (D.retractionMap E) F hF a, ?_⟩
  exact coveringLiftDeck_intertwines N.halfPlaneCover_covering (D.retractionMap E) F hF a

/-- The original data themselves produce a global real fractional-linear
isometry agreeing with the genuine lifted comparison on a nonempty open ball.
Its orientation and the descent to whole extensions are not yet asserted. -/
theorem OriginalNielsenExtension.exists_retractionMap_lift_realGL_germ :
    ∃ F : C(ℍ, ℍ),
      (∀ z, N.halfPlaneCover (F z) = D.retractionMap E (M.halfPlaneCover z)) ∧
      (∃ φ : deck M.halfPlaneCover →* deck N.halfPlaneCover,
        ∀ g z, F (g • z) = φ g • F z) ∧
      ∃ g : GL (Fin 2) ℝ, ∃ a : ℍ, ∃ r : ℝ, 0 < r ∧
        M.halfPlaneCover a ∈ D.interiorOpen ∧ ∀ x ∈ Metric.ball a r, g • x = F x := by
  obtain ⟨y, hy⟩ := D.interiorOpen_nonempty
  obtain ⟨a, ha⟩ := M.halfPlaneCover_surjective y
  have haD : M.halfPlaneCover a ∈ D.interiorOpen := ha.symm ▸ hy
  obtain ⟨F, hF, hlocal, φ, hφ⟩ := D.exists_retractionMap_halfPlane_lift E a
  obtain ⟨r, hr, hd⟩ := hlocal a haD
  obtain ⟨g, hg⟩ := Hyperbolic.exists_realGL_eqOn_of_dist_eq_on_open Metric.isOpen_ball
    ⟨a, Metric.mem_ball_self hr⟩ F hd
  exact ⟨F, hF, ⟨φ, hφ⟩, g, a, r, hr, haD, hg⟩

end LowDimensionalTopology.Geometry.Surfaces
