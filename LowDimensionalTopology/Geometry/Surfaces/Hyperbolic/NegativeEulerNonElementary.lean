module
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Singular.Sphere
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AbelianRiemannClassification
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AbelianRiemannClassification
public import LowDimensionalTopology.Geometry.Fuchsian.Elementary.CyclicOrbitCircles

/-!
# Negative Euler characteristic excludes elementary hyperbolic surface groups

The original surface's actual finite-CW Euler characteristic is computed using
Tau Ceti's singular homology of spheres. The existing conformal classification
of hyperbolic surfaces with abelian fundamental group leaves only the disc,
punctured disc and annulus. Their actual homeomorphisms and homotopy equivalences
force Euler characteristic one or zero. The exact group of any given model is
therefore non-elementary when the original Euler characteristic is negative.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups DiscreteGroups.Action

def circleTopCatSphereHomeomorph : Circle ≃ₜ TopCat.sphere.{0} 1 :=
  (TauCeti.sphereHomeomorphOfFinrankEq (E := ℂ)
    (F := EuclideanSpace ℝ (ULift.{0} (Fin 2))) (by simp)).trans
    (TauCeti.diskBoundaryHomeomorph 2).symm

theorem circle_eulerChar (h : TauCeti.FiniteCWType Circle) :
    @TauCeti.eulerChar Circle _ h = 0 := by
  let := h
  let E := circleTopCatSphereHomeomorph
  let := E.symm.finiteCWType
  rw [E.eulerChar_eq, TauCeti.eulerChar_eq_finsum_finrank_singularHomology (TopCat.sphere.{0} 1) ℚ]
  have hrank (n : ℕ) :
      Module.finrank ℚ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
            (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of (TopCat.sphere.{0} 1))) = (if n = 1 then 1 else 0) + if n = 0 then 1 else 0 := by
    simpa only [Module.finrank_self] using
      ModuleCat.finrank_singularHomology_sphere (ModuleCat.of ℚ ℚ) 1 n
  simp_rw [hrank]
  rw [finsum_eq_sum_of_support_subset _ (s := ({0, 1} : Finset ℕ)) (by
    intro n hn
    by_contra h
    have hn0 : n ≠ 0 := fun hn0 => h (by simp [hn0])
    have hn1 : n ≠ 1 := fun hn1 => h (by simp [hn1])
    simp [Function.mem_support, hn0, hn1] at hn)]
  norm_num

/-- The actual radial band has the homotopy type of its angular circle. -/
def circularBandCircleHomotopyEquiv (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    {z : ℂ // a < ‖z‖ ∧ ‖z‖ < b} ≃ₕ Circle := by
  let : ContractibleSpace (Ioo a b) :=
    (convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr hab)
  exact (circularBandHomeomorph a b ha).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
      (ContractibleSpace.hequiv_unit (Ioo a b)).some).trans
      (Homeomorph.prodUnique Circle Unit).toHomotopyEquiv)

theorem eulerChar_eq_zero_of_circleHomotopyEquiv {X : Type} [TopologicalSpace X]
    [TauCeti.FiniteCWType X] (E : X ≃ₕ Circle) : TauCeti.eulerChar X = 0 := by
  let := E.symm.finiteCWType
  exact E.eulerChar_eq.trans (circle_eulerChar inferInstance)

/-- The existing actual conformal classification and the homology of the
ordinary circle exclude every abelian hyperbolic surface of negative Euler
characteristic. No compactness or surface classification certificate is added. -/
theorem IsHyperbolicType.not_fundamentalGroup_commute_of_negative_euler
    {X : Type} [TopologicalSpace X] [TauCeti.FiniteCWType X]
    (R : RiemannSurface X) (hR : IsHyperbolicType R)
    (hχ : TauCeti.eulerChar X < 0) (x : X) :
    ¬ ∀ a b : FundamentalGroup X x, Commute a b := by
  intro hcomm
  rcases hR.cyclic_conformal_trichotomy_of_fundamentalGroup_commute R x hcomm with
    hdisc | hpunct | ⟨r, hr, hann⟩
  · obtain ⟨f, hf, hbij⟩ := hdisc
    let : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace (Metric.nonempty_ball.mpr zero_lt_one)
    let : ContractibleSpace extendedUnitDisc := discFiniteHomeomorph.contractibleSpace
    let : ContractibleSpace X := (hf.toHomeomorph hbij).contractibleSpace
    rw [TauCeti.eulerChar_of_contractibleSpace] at hχ
    norm_num at hχ
  · obtain ⟨f, hf, hbij⟩ := hpunct
    let E : X ≃ₕ Circle := (hf.toHomeomorph hbij).toHomotopyEquiv.trans
      (unitPuncturedDiscBandHomeomorph.toHomotopyEquiv.trans
        (circularBandCircleHomotopyEquiv 0 1 le_rfl zero_lt_one))
    rw [eulerChar_eq_zero_of_circleHomotopyEquiv E] at hχ
    exact (lt_irrefl 0) hχ
  · obtain ⟨f, hf, hbij⟩ := hann
    let E : X ≃ₕ Circle := (hf.toHomeomorph hbij).toHomotopyEquiv.trans
      (circularBandCircleHomotopyEquiv 1 r zero_le_one hr)
    rw [eulerChar_eq_zero_of_circleHomotopyEquiv E] at hχ
    exact (lt_irrefl 0) hχ

/-- In particular, the group of the given actual model is non-elementary.
The elementary alternative is cyclic, whose actual quotient covering makes
the original based fundamental group abelian. -/
theorem HyperbolicSurfaceModel.nonElementary_of_negative_euler
    {X : Type} [TopologicalSpace X] [TauCeti.FiniteCWType X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (hχ : TauCeti.eulerChar X < 0) : IsNonElementary M.group := by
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
  apply hR.not_fundamentalGroup_commute_of_negative_euler R hχ x
  intro a b
  change a * b = b * a
  apply j.injective
  rw [map_mul, map_mul, mul_comm]

end LowDimensionalTopology.Geometry.Surfaces
