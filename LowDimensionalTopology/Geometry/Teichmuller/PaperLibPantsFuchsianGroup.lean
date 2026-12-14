/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the project-local pants tiling of The PaperLib contributors,
google-deepmind/formal-papers commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibRealPSLGeometry
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsIntrinsicComponent
public import LowDimensionalTopology.Geometry.Fuchsian.Elementary.CyclicOrbitCircles
public import LowDimensionalTopology.Geometry.Fuchsian.PantsQuotientModel

/-! The exact stabilizer of each actual standard pants tile is a
non-elementary finitely generated original Fuchsian group. Its own
canonical quotient retains the actual projective action and the real
Cayley coordinate. Neither pants topology nor a free basis is input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise IsMulCommutative

namespace TauCeti.UpperHalfPlane.PantsDecomposition

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type} [Fintype ι] [Nonempty ι]
  (P : PantsDecomposition Γ ι)

/-- The first two genuine inward peripheral elements do not commute. -/
theorem pants_generators_not_commute (p : ι) : ¬ Commute (P.gen p 0) (P.gen p 1) := by
  intro hcomm
  have hc : (P.gen p 1 : PSL(2, ℝ)) * (P.gen p 0 : PSL(2, ℝ)) *
      (P.gen p 1 : PSL(2, ℝ))⁻¹ = (P.gen p 0 : PSL(2, ℝ)) := by
    have he := congrArg (fun γ : Γ => (γ : PSL(2, ℝ))) hcomm.eq.symm
    change (P.gen p 1 : PSL(2, ℝ)) * (P.gen p 0 : PSL(2, ℝ)) =
      (P.gen p 0 : PSL(2, ℝ)) * (P.gen p 1 : PSL(2, ℝ)) at he
    rw [he]
    group
  have hsm : (P.gen p 1 : PSL(2, ℝ)) • range (geodesicLine (P.axis p 0)) =
      range (geodesicLine (P.axis p 0)) := by
    have hh := range_geodesicLine_hyperbolicAxis_conj (P.gen p 1 : PSL(2, ℝ))
      (P.isHyperbolic p 0)
    simpa only [hc, P.axis_def] using hh.symm
  have heq : range (geodesicLine (P.axis p 0)) = range (geodesicLine (P.axis p 1)) := by
    simpa only [P.axis_def] using
      range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq (P.isHyperbolic p 1) hsm
  have hdis : Disjoint (range (geodesicLine (P.axis p 0)))
      (range (geodesicLine (P.axis p 1))) := by
    rw [P.axis_def, P.axis_def]
    exact ((areUltraparallel_iff_disjoint _ _).mp (P.isCCW p).areUltraparallel_01).1
  have hx := mem_range_self (f := geodesicLine (P.axis p 0)) (0 : ℝ)
  exact disjoint_left.mp hdis hx (heq ▸ hx)

/-- The literal stabilizer is not cyclic; this follows from its actual
separated peripheral axes, independently of any surface classification. -/
theorem pantsSubgroup_not_isCyclic (p : ι) : ¬ IsCyclic (P.pantsSubgroup p) := by
  intro hc
  let := hc
  let a : P.pantsSubgroup p := ⟨P.gen p 0, P.gen_mem_pantsSubgroup p 0⟩
  let b : P.pantsSubgroup p := ⟨P.gen p 1, P.gen_mem_pantsSubgroup p 1⟩
  apply P.pants_generators_not_commute p
  exact congrArg Subtype.val (mul_comm a b)

end TauCeti.UpperHalfPlane.PantsDecomposition

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian DiscreteGroups
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.PantsDecomposition

variable {g : ℕ} (hg : 2 ≤ g)
local notation "P" => standardPantsDecomposition hg

private theorem native_pantsGroup_discrete (p : Fin (2 * g - 3 + 1)) :
    DiscreteTopology ((P).pantsGroup p) := (P).discreteTopology_pantsGroup p

/-- The source exact stabilizer as a subgroup of the native real PSL group. -/
def paperLibPantsNativeGroupEquiv (p : Fin (2 * g - 3 + 1)) :
    (P).pantsSubgroup p ≃* (P).pantsGroup p :=
  (((P).pantsSubgroup p).equivMapOfInjective
    (hyperbolicSurfaceGroup hg).subtype Subtype.val_injective).trans
      (MulEquiv.subgroupCongr ((P).pantsGroup_def p).symm)

/-- Genuine original half-plane data for the same source stabilizer. -/
theorem paperLibPantsHalfPlaneData (p : Fin (2 * g - 3 + 1)) :
    HalfPlaneFuchsianGroup (paperLibRealPSLMobiusGroup ((P).pantsGroup p)) := by
  let := native_pantsGroup_discrete hg p
  exact paperLibRealPSLHalfPlaneData ((P).pantsGroup p)

/-- Every nonidentity element of this same source subgroup is hyperbolic. -/
theorem paperLibPantsMobiusGroup_purelyHyperbolic (p : Fin (2 * g - 3 + 1)) :
    ∀ f ∈ paperLibRealPSLMobiusGroup ((P).pantsGroup p), f ≠ 1 → MobiusHyperbolic f := by
  intro f hf hne
  obtain ⟨γ, hγ, rfl⟩ := hf
  obtain ⟨δ, _hδ, hδγ⟩ := ((P).mem_pantsGroup_iff p γ).mp hγ
  have hδne : δ ≠ 1 := by
    intro he
    apply hne
    rw [← hδγ, he, Subgroup.coe_one, map_one]
  apply paperLibRealPSLMobiusHom_hyperbolic
  rw [← hδγ]
  exact isHyperbolic_hyperbolicSurfaceGroup hg hδne

theorem paperLibPantsMobiusGroup_noElliptic (p : Fin (2 * g - 3 + 1)) :
    ∀ f ∈ paperLibRealPSLMobiusGroup ((P).pantsGroup p), ¬ MobiusElliptic f := by
  intro f hf hell
  exact (paperLibPantsMobiusGroup_purelyHyperbolic hg p f hf hell.1).1.not_elliptic hell

/-- Actual separated peripheral elements exclude the elementary cyclic
alternative in the genuine original Fuchsian group. -/
theorem paperLibPantsMobiusGroup_nonElementary (p : Fin (2 * g - 3 + 1)) :
    IsNonElementary (paperLibRealPSLMobiusGroup ((P).pantsGroup p)) := by
  intro he
  have hc := (paperLibPantsHalfPlaneData hg p).asFuchsianDisc.elementary_noElliptic_isCyclic
    he (paperLibPantsMobiusGroup_noElliptic hg p)
  let e := (paperLibPantsNativeGroupEquiv hg p).trans
    (paperLibRealPSLMobiusGroupEquiv ((P).pantsGroup p))
  exact (P).pantsSubgroup_not_isCyclic p (e.isCyclic.mpr hc)

/-- The original geometric subgroup is generated by the same two actual
native peripheral transformations. -/
theorem paperLibPantsMobiusGroup_eq_closure_pair (p : Fin (2 * g - 3 + 1)) :
    paperLibRealPSLMobiusGroup ((P).pantsGroup p) =
      Subgroup.closure ({paperLibRealPSLMobiusHom ((P).gen p 0),
        paperLibRealPSLMobiusHom ((P).gen p 1)} : Set complexMobiusGroup) := by
  rw [paperLibRealPSLMobiusGroup, (P).pantsGroup_def,
    (P).pantsSubgroup_eq_closure_pair, MonoidHom.map_closure,
    image_pair, MonoidHom.map_closure, image_pair]
  rfl

theorem paperLibPantsMobiusGroup_fg (p : Fin (2 * g - 3 + 1)) :
    (paperLibRealPSLMobiusGroup ((P).pantsGroup p)).FG := by
  apply (Subgroup.fg_iff _).mpr
  exact ⟨_, (paperLibPantsMobiusGroup_eq_closure_pair hg p).symm, (finite_singleton _).insert _⟩

/-- The whole genuine source group in its canonical Cayley disc coordinate. -/
def paperLibPantsDiscGroup (p : Fin (2 * g - 3 + 1)) : Subgroup complexMobiusGroup :=
  Action.Actions.subgroupConjugate cayleyMobius (paperLibRealPSLMobiusGroup ((P).pantsGroup p))

theorem paperLibPantsDiscGroup_fg (p : Fin (2 * g - 3 + 1)) :
    (paperLibPantsDiscGroup hg p).FG := by
  obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff _).mp (paperLibPantsMobiusGroup_fg hg p)
  apply (Subgroup.fg_iff _).mpr
  refine ⟨(MulAut.conj cayleyMobius) '' S, ?_, hfin.image _⟩
  change Subgroup.closure ((MulAut.conj cayleyMobius).toMonoidHom '' S) = _
  rw [← MonoidHom.map_closure, hS]
  rfl

theorem paperLibPantsDiscData (p : Fin (2 * g - 3 + 1)) :
    UnitDiscFuchsianGroup (paperLibPantsDiscGroup hg p) :=
  (paperLibPantsHalfPlaneData hg p).cayleyData

theorem paperLibPantsDiscGroup_nonElementary (p : Fin (2 * g - 3 + 1)) :
    IsNonElementary (paperLibPantsDiscGroup hg p) :=
  (paperLibPantsMobiusGroup_nonElementary hg p).conjugation cayleyMobius

theorem paperLibPantsDiscGroup_noElliptic (p : Fin (2 * g - 3 + 1)) :
    ∀ f ∈ paperLibPantsDiscGroup hg p, f ≠ 1 → ¬ MobiusElliptic f := by
  intro f hf _hne hell
  obtain ⟨a, ha, he⟩ := hf
  change cayleyMobius * a * cayleyMobius⁻¹ = f at he
  apply paperLibPantsMobiusGroup_noElliptic hg p a ha
  apply (mobiusElliptic_conjugation a cayleyMobius).mp
  rw [he]
  exact hell

/-- The actual canonical quotient model; no topology or signature is postulated. -/
def paperLibPantsQuotientModel (p : Fin (2 * g - 3 + 1)) :
    HyperbolicSurfaceModel (threeBoundaryQuotientRiemannSurface (paperLibPantsDiscData hg p)) :=
  threeBoundaryQuotientModel (paperLibPantsDiscData hg p) (paperLibPantsDiscGroup_noElliptic hg p)

end LowDimensionalTopology.Geometry.Teichmuller
