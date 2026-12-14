/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsInteriorCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.SpectrumRadialProductRestriction
public import LowDimensionalTopology.Geometry.Surfaces.FiniteSpectrumMinProduct
public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumClosure

/-! The exact reciprocal-minimum radial coordinates on the original positive pants cone. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)
    {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → EssentialSimpleCircle X)

/-- The unchanged weighted-intersection closure where every specified pants
coordinate is strictly positive. -/
def pantsIntersectionSpectrumDomain : Set (NonnegativeSpectrum X) :=
  {f | f ∈ nonzeroWeightedIntersectionSpectrumClosure R hg hgenus hGeom ∧
    ∀ j, 0 < (f (L j).freeClass : ℝ)}

/-- The positive finite-coordinate ray domain restricted to the actual
projective intersection boundary. -/
def pantsBoundaryRayDomain : Set (finiteSpectrumProjectiveDomain Finset.univ
    (fun j => (L j).freeClass)) :=
  {w | w.val ∈ originalThurstonBoundary R hg hgenus hGeom}

/-- The same actual intersection cone, inside the minimum-coordinate domain,
with its selected minimum strictly greater than one. -/
def pantsMinimumChartSource : Set (positiveFiniteSpectrumDomain Finset.univ
    (fun j => (L j).freeClass)) :=
  {f | projectivizeNonnegativeSpectrum f.val ∈ originalThurstonBoundary R hg hgenus hGeom ∧
    1 < testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) f.val.val}

/-- Only subtype regrouping is needed to view the original thick cone in the
already proved positive-spectrum minimum chart. -/
def pantsIntersectionMinSourceHomeomorph :
    pantsSpectrumThickPart (pantsIntersectionSpectrumDomain R hg hgenus hGeom L) L 1 ≃ₜ
      pantsMinimumChartSource R hg hgenus hGeom L where
  toFun x := by
    let v : NonzeroNonnegativeSpectrum X := ⟨x.val.val, by
      intro he
      exact x.val.property.1.2 (mem_singleton_iff.mpr he)⟩
    let f : positiveFiniteSpectrumDomain Finset.univ (fun j => (L j).freeClass) :=
      ⟨v, fun j _ => zero_lt_one.trans (x.property j)⟩
    refine ⟨f, ?_, ?_⟩
    · exact (projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff
        R hg hgenus hGeom v).mpr x.val.property.1.1
    · exact (lt_testMin_iff Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) _ 1).mpr
        (fun j _ => x.property j)
  invFun f := by
    have hclosure := (projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff
      R hg hgenus hGeom f.val.val).mp f.property.1
    have hthick : ∀ j, 1 < (f.val.val.val (L j).freeClass : ℝ) := by
      exact fun j => (lt_testMin_iff Finset.univ Finset.univ_nonempty
        (fun j => (L j).freeClass) _ 1).mp f.property.2 j (Finset.mem_univ j)
    refine ⟨⟨f.val.val.val, ⟨hclosure, ?_⟩, fun j => zero_lt_one.trans (hthick j)⟩, hthick⟩
    exact fun he => f.val.val.property (mem_singleton_iff.mp he)
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv f := by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- The original thick positive intersection cone is the product of its
boundary ray domain and the actual reciprocal-minimum open unit interval. -/
def pantsIntersectionMinCoordinates :
    pantsSpectrumThickPart (pantsIntersectionSpectrumDomain R hg hgenus hGeom L) L 1 ≃ₜ
      pantsBoundaryRayDomain R hg hgenus hGeom L × Ioo (0 : ℝ) 1 :=
  (pantsIntersectionMinSourceHomeomorph R hg hgenus hGeom L).trans
    (restrictRadialProductAboveOne
      (finiteSpectrumMinHomeomorph Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass))
      (pantsBoundaryRayDomain R hg hgenus hGeom L))

@[simp] theorem pantsIntersectionMinCoordinates_fst_val
    (x : pantsSpectrumThickPart (pantsIntersectionSpectrumDomain R hg hgenus hGeom L) L 1) :
    (pantsIntersectionMinCoordinates R hg hgenus hGeom L x).1.val.val =
      projectivizeNonnegativeSpectrum ⟨x.val.val, by
        intro he
        exact x.val.property.1.2 (mem_singleton_iff.mpr he)⟩ := rfl

@[simp] theorem pantsIntersectionMinCoordinates_snd_val
    (x : pantsSpectrumThickPart (pantsIntersectionSpectrumDomain R hg hgenus hGeom L) L 1) :
    (pantsIntersectionMinCoordinates R hg hgenus hGeom L x).2.val =
      (testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) x.val.val)⁻¹ := rfl

/-- The inverse chart rescales the unique minimum-one representative by the
reciprocal interval parameter, in every original spectrum coordinate. -/
@[simp] theorem pantsIntersectionMinCoordinates_symm_val
    (w : pantsBoundaryRayDomain R hg hgenus hGeom L) (t : Ioo (0 : ℝ) 1) :
    ((pantsIntersectionMinCoordinates R hg hgenus hGeom L).symm (w, t)).val.val =
      scaleNonnegativeSpectrumPositive ⟨t.val⁻¹, inv_pos.mpr t.property.1⟩
        (finiteSpectrumMinSection Finset.univ Finset.univ_nonempty
          (fun j => (L j).freeClass) w.val).val := rfl

end LowDimensionalTopology.Geometry.Teichmuller
