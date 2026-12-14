/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteTypeWholeModel
public import LowDimensionalTopology.Geometry.Surfaces.RetainedPresentationEmbedding
public import LowDimensionalTopology.Geometry.Fuchsian.Signature.CofiniteSignatures
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.Boundary.FiniteAreaPolygonBoundary
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.GeneralizedFundamentalDomains
public import LowDimensionalTopology.Geometry.Fuchsian.Covolume.FiniteAreaCuspCompactness
public import LowDimensionalTopology.Geometry.Fuchsian.Cusp.CuspCompletionConjugacy

/-! The actual no-funnel surface with no boundary and finitely generated fundamental group has a finite conformal presentation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open Fuchsian MeasureTheory

local instance : MeasurableSpace ExtendedComplex := borel _
local instance : BorelSpace ExtendedComplex := ⟨rfl⟩
local instance : MeasurableSpace extendedUnitDisc := borel _
local instance : BorelSpace extendedUnitDisc := ⟨rfl⟩

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}

set_option backward.isDefEq.respectTransparency false in
/-- Fill precisely the parabolic ends in the given analytic structure.
Finite generation supplies finite core area and the original no-funnel
hypothesis makes the core the whole surface. -/
theorem OriginalCompleteGeodesicBoundaryMetric.hasFinitePresentation_of_fg_of_empty_boundary
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set S)ᶜ = ∅)
    (hnegative : OriginalNegativeEulerBetti S) (hno : OriginalHasNoFunnelEnds G)
    (s : S) (hfg : Group.FG (FundamentalGroup S s)) :
    HasFiniteRetainedConformalPresentation U A := by
  obtain ⟨R, M, _, _, hbackward, hmetric⟩ := G.exists_boundaryless_hyperbolic_model hB
  have hNE := M.nonElementary_of_negative_betti hnegative
  have hFG := (M.fundamentalGroup_fg_iff s).mp hfg
  have hcore := nielsenCore_eq_univ_of_originalHasNoFunnelEnds M G
    (fun x y => (hmetric x y).symm) hNE hFG hno
  let D := originalHyperbolicDiscGroup M
  obtain ⟨w, hw⟩ := finite_area_exists_dirichlet_center D
  let F : Set extendedUnitDisc := dirichletDomain D w
  have hfund : IsFuchsianFundamentalDomain D F := dirichletDomain_fundamental D w hw
  have hFarea : geometricModelArea D.asFuchsianDisc F ≠ ⊤ := by
    rw [geometricModelArea_asUnitDisc]
    have hh := finitelyGenerated_nielsenCoreArea_ne_top D hNE hFG hfund
    rwa [fuchsianNielsenCoreArea, hcore, inter_univ] at hh
  have hfund' : DiscreteGroups.Action.IsFundamentalDomain M.group
      (fuchsianGeometricDomain D.asFuchsianDisc).carrier
      (geometricModelArea D.asFuchsianDisc) F := by
    rw [geometricModelArea_asUnitDisc]
    exact hfund
  let D' := D.asFuchsianDisc
  let := finite_area_fuchsianCuspCompletion_compact D' F hfund' hFarea
  let := finite_area_parabolic_classes_finite D' F hfund' hFarea
  let R' := ClosedRiemannSurface.ofRiemannSurface (fuchsianCuspCompletionRiemannSurface D')
  let i := fuchsianCuspCompletionOld D' ∘ M.homeomorph
  have hi : IsEmbedding i :=
    (fuchsianCuspCompletionOld_isOpenEmbedding D').isEmbedding.comp M.homeomorph.isEmbedding
  have hfinite : (range i)ᶜ.Finite := by
    rw [show i = _ from rfl, range_comp, M.homeomorph.surjective.range_eq, image_univ]
    exact fuchsianCuspCompletion_old_complement_finite D'
  have ha : RiemannAnalyticMap R.toRiemannAtlas R'.toRiemannAtlas i :=
    (fuchsianCuspCompletionOld_analytic D').comp M.analytic
  exact hasFiniteRetainedConformalPresentation_of_finite_complement R' i hi hfinite
    (originalInterior_full_of_empty_boundary U hB) (ha.comp hbackward)


end LowDimensionalTopology.Geometry.Surfaces
