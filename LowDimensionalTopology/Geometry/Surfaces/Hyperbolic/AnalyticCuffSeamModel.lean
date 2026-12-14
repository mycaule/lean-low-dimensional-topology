/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicBoundaryGluing
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLifting

/-!
# The actual analytic two-sector cuff seam

Two closed right hyperbolic half-planes are identified on their boundaries
by the genuine analytic map `z ↦ -exp(t)/z`. Their literal quotient is
homeomorphic to the entire hyperbolic plane. Both original open sheets
embed analytically in the constructed quotient atlas. This supplies the
normalized local seam model, with the real shift and boundary reversal
retained explicitly; it is not a global finite-pants atlas theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- The two actual closed sectors are unfolded by identity and the
positive analytic side-reversing cuff isometry. -/
def analyticCuffSeamMap (t : ℝ) (p : Bool × originalBorderedHalfPlane) : ℍ :=
  if p.1 then p.2.val else cyclicBoundaryLift t • p.2.val

theorem analyticCuffSeamMap_continuous (t : ℝ) : Continuous (analyticCuffSeamMap t) := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  cases b
  · exact (continuous_const_smul _).comp continuous_subtype_val
  · exact continuous_subtype_val

/-- The quotient uses the concrete unfolded sectors. The following
theorem identifies its relation explicitly with the boundary pairing. -/
def analyticCuffSeamSetoid (t : ℝ) : Setoid (Bool × originalBorderedHalfPlane) :=
  Setoid.ker (analyticCuffSeamMap t)

theorem analyticCuffSeamMap_eq_iff (t : ℝ) (p q : Bool × originalBorderedHalfPlane) :
    analyticCuffSeamMap t p = analyticCuffSeamMap t q ↔
      p = q ∨ (p.1 ≠ q.1 ∧ q.2.val = cyclicBoundaryLift t • p.2.val) := by
  rcases p with ⟨b, x⟩
  rcases q with ⟨c, y⟩
  cases b <;> cases c
  · change cyclicBoundaryLift t • x.val = cyclicBoundaryLift t • y.val ↔ _
    simp only [(MulAction.injective (cyclicBoundaryLift t)).eq_iff, Subtype.val_inj,
      Prod.mk.injEq, true_and, ne_eq, not_true_eq_false, false_and, or_false]
  · change cyclicBoundaryLift t • x.val = y.val ↔ _
    simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, ne_eq, not_false_eq_true,
      true_and, false_or]
    exact eq_comm
  · change x.val = cyclicBoundaryLift t • y.val ↔ _
    simp only [Prod.mk.injEq, Bool.true_eq_false, false_and, ne_eq, not_false_eq_true,
      true_and, false_or]
    have hi (z : ℍ) : cyclicBoundaryLift t • (cyclicBoundaryLift t • z) = z :=
      cyclicBoundaryLift_involutive t z
    constructor
    · intro h
      have hh := congrArg (fun z : ℍ => cyclicBoundaryLift t • z) h
      rw [hi] at hh
      exact hh.symm
    · intro h
      rw [h, hi]
  · change x.val = y.val ↔ _
    simp only [Subtype.val_inj, Prod.mk.injEq, true_and, ne_eq, not_true_eq_false,
      false_and, or_false]

/-- Opposite-sheet identifications occur only on the actual physical axis. -/
theorem analyticCuffSeamMap_cross_axis (t : ℝ) (x y : originalBorderedHalfPlane)
    (h : y.val = cyclicBoundaryLift t • x.val) : x.val.re = 0 ∧ y.val.re = 0 := by
  have hxpos : ¬ 0 < x.val.re := by
    intro hx
    have hyneg := (cyclicBoundaryLift_negative_iff t x.val).mpr hx
    rw [← h] at hyneg
    exact not_lt_of_ge y.property hyneg
  have hypos : ¬ 0 < y.val.re := by
    rw [h, cyclicBoundaryLift_positive_iff]
    exact not_lt_of_ge x.property
  exact ⟨le_antisymm (not_lt.mp hxpos) x.property,
    le_antisymm (not_lt.mp hypos) y.property⟩

theorem analyticCuffSeamMap_surjective (t : ℝ) : Function.Surjective (analyticCuffSeamMap t) := by
  intro z
  by_cases hz : 0 ≤ z.re
  · exact ⟨(true, ⟨z, hz⟩), rfl⟩
  · have hRz : 0 ≤ (cyclicBoundaryLift t • z : ℍ).re :=
      ((cyclicBoundaryLift_positive_iff t z).mpr (not_le.mp hz)).le
    exact ⟨(false, ⟨cyclicBoundaryLift t • z, hRz⟩), cyclicBoundaryLift_involutive t z⟩

theorem analyticCuffSeamMap_isClosedMap (t : ℝ) : IsClosedMap (analyticCuffSeamMap t) := by
  have hclosed : IsClosed {z : ℍ | 0 ≤ z.re} := isClosed_le continuous_const UpperHalfPlane.continuous_re
  have hinc : IsClosedEmbedding (Subtype.val : originalBorderedHalfPlane → ℍ) :=
    hclosed.isClosedEmbedding_subtypeVal
  have hrev : IsClosedEmbedding (fun z : originalBorderedHalfPlane => cyclicBoundaryLift t • z.val) :=
    (isometry_smul ℍ (cyclicBoundaryLift t)).isClosedEmbedding.comp hinc
  intro C hC
  have himage : analyticCuffSeamMap t '' C =
      (Subtype.val : originalBorderedHalfPlane → ℍ) '' (Prod.mk true ⁻¹' C) ∪
        (fun z : originalBorderedHalfPlane => cyclicBoundaryLift t • z.val) '' (Prod.mk false ⁻¹' C) := by
    ext z
    constructor
    · rintro ⟨⟨b, x⟩, hx, rfl⟩
      cases b
      · exact Or.inr ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨(true, x), hx, rfl⟩
      · exact ⟨(false, x), hx, rfl⟩
  rw [himage]
  exact (hinc.isClosedMap _ (hC.preimage (continuous_const.prodMk continuous_id))).union
    (hrev.isClosedMap _ (hC.preimage (continuous_const.prodMk continuous_id)))

/-- The literal two-sector analytic cuff gluing is the full hyperbolic plane. -/
def analyticCuffSeamHomeomorph (t : ℝ) : Quotient (analyticCuffSeamSetoid t) ≃ₜ ℍ := by
  let q : C(Bool × originalBorderedHalfPlane, ℍ) :=
    ⟨analyticCuffSeamMap t, analyticCuffSeamMap_continuous t⟩
  have hq : IsQuotientMap q := (analyticCuffSeamMap_isClosedMap t).isQuotientMap
    (analyticCuffSeamMap_continuous t) (analyticCuffSeamMap_surjective t)
  exact hq.homeomorph

theorem analyticCuffSeamHomeomorph_apply (t : ℝ) (p : Bool × originalBorderedHalfPlane) :
    analyticCuffSeamHomeomorph t (Quotient.mk (analyticCuffSeamSetoid t) p) =
      analyticCuffSeamMap t p := rfl

/-- The actual glued model carries its constructed complex atlas. -/
def analyticCuffSeamRiemannSurface (t : ℝ) : RiemannSurface (Quotient (analyticCuffSeamSetoid t)) where
  toRiemannAtlas := (RiemannAtlas.ofManifold ℍ).liftLocalHomeomorph
    (analyticCuffSeamHomeomorph t) (analyticCuffSeamHomeomorph t).isLocalHomeomorph
  t2Space := (analyticCuffSeamHomeomorph t).isEmbedding.t2Space
  connectedSpace := (analyticCuffSeamHomeomorph t).symm.surjective.connectedSpace
    (analyticCuffSeamHomeomorph t).symm.continuous

def analyticCuffSeamInteriorAtlas : RiemannAtlas {z : ℍ | 0 < z.re} :=
  (RiemannAtlas.ofManifold ℍ).liftLocalHomeomorph Subtype.val
    (isOpen_lt continuous_const UpperHalfPlane.continuous_re).isOpenEmbedding_subtypeVal.isLocalHomeomorph

def analyticCuffSeamInteriorSheet (t : ℝ) (b : Bool) (z : {z : ℍ | 0 < z.re}) :
    Quotient (analyticCuffSeamSetoid t) :=
  Quotient.mk _ (b, (⟨z.val, z.property.le⟩ : originalBorderedHalfPlane))

/-- Both actual open sheets embed analytically in the constructed quotient
atlas; the second chart is a positive analytic isometry, including its
exact boundary-clock reversal. -/
theorem analyticCuffSeamInteriorSheet_analytic (t : ℝ) (b : Bool) :
    RiemannAnalyticMap analyticCuffSeamInteriorAtlas
      (analyticCuffSeamRiemannSurface t).toRiemannAtlas (analyticCuffSeamInteriorSheet t b) := by
  have he : RiemannAnalyticMap (analyticCuffSeamRiemannSurface t).toRiemannAtlas
      (RiemannAtlas.ofManifold ℍ) (analyticCuffSeamHomeomorph t) :=
    (RiemannAtlas.ofManifold ℍ).liftLocalHomeomorph_projection_analytic
      (analyticCuffSeamHomeomorph t) (analyticCuffSeamHomeomorph t).isLocalHomeomorph
  have hs : Continuous (analyticCuffSeamInteriorSheet t b) := by
    apply continuous_quotient_mk'.comp
    exact continuous_const.prodMk (continuous_subtype_val.subtype_mk _)
  apply RiemannAnalyticMap.of_comp_localHomeomorph he
    (analyticCuffSeamHomeomorph t).isLocalHomeomorph hs
  have hval : RiemannAnalyticMap analyticCuffSeamInteriorAtlas (RiemannAtlas.ofManifold ℍ)
      (Subtype.val : {z : ℍ | 0 < z.re} → ℍ) :=
    (RiemannAtlas.ofManifold ℍ).liftLocalHomeomorph_projection_analytic _ _
  cases b
  · exact (cyclicBoundaryLift_analytic t).comp hval
  · exact hval

end LowDimensionalTopology.Geometry.Surfaces
