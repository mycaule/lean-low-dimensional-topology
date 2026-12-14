module

public import LowDimensionalTopology.Statements.Teichmuller.OriginalFiniteTypePantsEquivalence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NegativeEulerNonElementary
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AbelianRiemannClassification
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AbelianRiemannClassification

/-! # Cardinal Betti negativity excludes elementary surface groups

The original condition permits infinite rational homology rank. Homotopy
invariance is proved for the actual cardinal ranks. Finite-dimensional rank
computations are used only for the genuine contractible and circle models.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups DiscreteGroups.Action

/-- The actual rational singular-homology cardinal ranks are homotopy invariant. -/
theorem originalRationalHomology_rank_eq_of_homotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (E : X ≃ₕ Y) (n : ℕ) :
    Module.rank ℚ (originalRationalHomology X n) =
      Module.rank ℚ (originalRationalHomology Y n) :=
  (E.singularHomologyIso (ModuleCat.of ℚ ℚ) n).toLinearEquiv.rank_eq

/-- This transports precisely the original inequality, including infinite ranks. -/
theorem OriginalNegativeEulerBetti.homotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : OriginalNegativeEulerBetti X) (E : X ≃ₕ Y) : OriginalNegativeEulerBetti Y := by
  unfold OriginalNegativeEulerBetti at *
  rw [← originalRationalHomology_rank_eq_of_homotopyEquiv E 0,
    ← originalRationalHomology_rank_eq_of_homotopyEquiv E 2,
    ← originalRationalHomology_rank_eq_of_homotopyEquiv E 1]
  exact h

/-- Contractible spaces have ranks one, zero, zero in these actual degrees. -/
theorem not_originalNegativeEulerBetti_of_contractible
    (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    ¬ OriginalNegativeEulerBetti X := by
  have hrank (n : ℕ) : Module.rank ℚ (originalRationalHomology X n) =
      ((if n = 0 then 1 else 0 : ℕ) : Cardinal) := by
    change Module.rank ℚ
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) = _
    rw [← Module.finrank_eq_rank]
    simp only [ModuleCat.finrank_singularHomology_of_contractibleSpace,
      Module.finrank_self]
  intro h
  unfold OriginalNegativeEulerBetti at h
  rw [hrank 0, hrank 2, hrank 1] at h
  norm_num at h

/-- The circle has actual rational cardinal ranks one, one, zero. -/
theorem not_originalNegativeEulerBetti_circle : ¬ OriginalNegativeEulerBetti Circle := by
  let E := circleTopCatSphereHomeomorph.toHomotopyEquiv
  have hrank (n : ℕ) : Module.rank ℚ (originalRationalHomology Circle n) =
      (((if n = 1 then 1 else 0) + if n = 0 then 1 else 0 : ℕ) : Cardinal) := by
    rw [originalRationalHomology_rank_eq_of_homotopyEquiv E n]
    change Module.rank ℚ
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.sphere.{0} 1))) = _
    rw [← Module.finrank_eq_rank]
    simp only [ModuleCat.finrank_singularHomology_sphere, Module.finrank_self]
  intro h
  unfold OriginalNegativeEulerBetti at h
  rw [hrank 0, hrank 2, hrank 1] at h
  norm_num at h

/-- A genuine circle homotopy type cannot satisfy the original negative
cardinal-Betti inequality. -/
theorem not_originalNegativeEulerBetti_of_circleHomotopyEquiv
    {X : Type} [TopologicalSpace X] (E : X ≃ₕ Circle) :
    ¬ OriginalNegativeEulerBetti X :=
  fun h => not_originalNegativeEulerBetti_circle (h.homotopyEquiv E)

/-- The actual conformal cyclic trichotomy excludes an abelian fundamental
group under the original cardinal Betti inequality, without finite CW type. -/
theorem IsHyperbolicType.not_fundamentalGroup_commute_of_negative_betti
    {X : Type} [TopologicalSpace X]
    (R : RiemannSurface X) (hR : IsHyperbolicType R)
    (hβ : OriginalNegativeEulerBetti X) (x : X) :
    ¬ ∀ a b : FundamentalGroup X x, Commute a b := by
  intro hcomm
  rcases hR.cyclic_conformal_trichotomy_of_fundamentalGroup_commute R x hcomm with
    hdisc | hpunct | ⟨r, hr, hann⟩
  · obtain ⟨f, hf, hbij⟩ := hdisc
    let : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace (Metric.nonempty_ball.mpr zero_lt_one)
    let : ContractibleSpace extendedUnitDisc := discFiniteHomeomorph.contractibleSpace
    let : ContractibleSpace X := (hf.toHomeomorph hbij).contractibleSpace
    exact not_originalNegativeEulerBetti_of_contractible X hβ
  · obtain ⟨f, hf, hbij⟩ := hpunct
    let E : X ≃ₕ Circle := (hf.toHomeomorph hbij).toHomotopyEquiv.trans
      (unitPuncturedDiscBandHomeomorph.toHomotopyEquiv.trans
        (circularBandCircleHomotopyEquiv 0 1 le_rfl zero_lt_one))
    exact not_originalNegativeEulerBetti_of_circleHomotopyEquiv E hβ
  · obtain ⟨f, hf, hbij⟩ := hann
    let E : X ≃ₕ Circle := (hf.toHomeomorph hbij).toHomotopyEquiv.trans
      (circularBandCircleHomotopyEquiv 1 r zero_le_one hr)
    exact not_originalNegativeEulerBetti_of_circleHomotopyEquiv E hβ

/-- The given model's exact group is non-elementary under the original
cardinal Betti inequality. No finite-area or finite-CW premise is inserted. -/
theorem HyperbolicSurfaceModel.nonElementary_of_negative_betti
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (hβ : OriginalNegativeEulerBetti X) :
    IsNonElementary M.group := by
  intro he
  let P : FuchsianDisc M.group :=
    ⟨extendedUnitDisc, extendedUnitDisc_isComplexOpenDisc, M.invariant, M.discontinuous⟩
  let : IsCyclic M.group := P.elementary_noElliptic_isCyclic he
    (fun f hf hell => M.no_elliptic f hf hell.1 hell)
  let : CommGroup M.group := IsCyclic.commGroup
  let D := unitDiscMobiusInvariantDomain M.group M.invariant
  let : SimplyConnectedSpace D.carrier := discRiemannSurface_simplyConnected
  let hp := mobiusDomain_noElliptic_covering D M.discontinuous M.no_elliptic
  obtain ⟨x⟩ := R.connectedSpace.toNonempty
  obtain ⟨z, hz⟩ := mobiusDomainProjection_surjective D (M.homeomorph x)
  let j : FundamentalGroup X x ≃* M.groupᵐᵒᵖ :=
    (fundamentalGroupHomeomorphMulEquiv M.homeomorph x).trans
      (hp.fundamentalGroupEquiv (x := M.homeomorph x) ⟨z, hz⟩)
  have hR := (isHyperbolicType_iff_nonempty_model R).mpr ⟨M⟩
  apply hR.not_fundamentalGroup_commute_of_negative_betti R hβ x
  intro a b
  change a * b = b * a
  apply j.injective
  rw [map_mul, map_mul, mul_comm]

end LowDimensionalTopology.Geometry.Surfaces
