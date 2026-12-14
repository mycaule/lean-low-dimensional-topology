/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrum
public import LowDimensionalTopology.Geometry.Surfaces.GeometricIntersectionHomeomorph
public import LowDimensionalTopology.Geometry.Surfaces.ClosedCurveIntersectionGeometry
public import LowDimensionalTopology.Geometry.Surfaces.FiniteIntersectionFillingSystem

/-! Full actual length transport under the original marking, for finite filling bounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane Classical

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)

/-- Reading a source marked spectrum through the inverse actual marking
recovers the full BV length of every simple geodesic on that same target,
for every actual circle parameterization of its trace. -/
theorem markedLengthSpectrum_inverse_marking_geodesic
    (m : MarkedRiemannSurface.{0,0} R)
    (M : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → m.carrier))
    (c : EssentialSimpleCircle m.carrier) (hc : range c.val = range q.curve) :
    (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m)
      ((essentialSimpleFreeClassEquiv m.marking.toHomeomorph).symm c.freeClass) : ℝ) =
      q.length.toReal := by
  let := m.surface.compactSpace
  let := m.surface.t2Space
  let e := m.marking.toHomeomorph
  let E := essentialSimpleFreeClassEquiv e
  obtain ⟨d, hdtrace, hdfree⟩ := q.exists_essentialSimpleCircle hq
  have hcd : c.freeClass = d.freeClass := c.freeClass_eq_of_range_eq d (hc.trans hdtrace.symm)
  rw [hcd]
  let c₀ := d.mapHomeomorph e.symm
  have hclass : E.symm d.freeClass = c₀.freeClass := rfl
  change (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) (E.symm d.freeClass) : ℝ) = _
  rw [hclass]
  apply markedLengthSpectrum_mk_eq R hg hR c₀ m M q
  apply s30b_fh_trans _ hdfree
  apply s30b_fh_of_eq
  intro t
  change e (e.symm (d.val (Circle.expLoop t))) = d.val (Circle.expLoop t)
  exact e.apply_symm_apply _

/-- The single geometric input needed for uniform domination of each
original marked spectrum coordinate by a fixed finite filling sum. -/
def FillingLengthBoundInGenus (g : ℕ) (hg : 2 ≤ g) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (S : ClosedRiemannSurface Y) (hS : S.HasGenus g)
    (hGeomS : Unproved.Surfaces.ClosedCurveIntersectionGeometry S hg hS)
    (M : HyperbolicSurfaceModel S.toRiemannSurface)
    (F : Finset (EssentialSimpleFreeClass Y)),
    (∀ a, ∃ b ∈ F, 0 < geometricIntersectionNumber S hg hS hGeomS a b) →
    ∀ ℓ : EssentialSimpleFreeClass Y → ℝ,
      (∀ q : OriginalClosedGeodesic M,
        Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y) →
        ∀ c : EssentialSimpleCircle Y, range c.val = range q.curve → ℓ c.freeClass = q.length.toReal) →
      ∀ a, ℓ a ≤ 2 * ((∑ b ∈ F, (geometricIntersectionNumber S hg hS hGeomS a b : ℝ)) + 1) *
        (∑ b ∈ F, ℓ b)

/-- The quantitative geometric filling inequality transfers to the whole
original marked Teichmuller space with exactly the same fixed source
intersection coefficient. -/
theorem markedLengthSpectrum_le_filling_sum_of_geometric_bound
    (hBound : FillingLengthBoundInGenus g hg)
    (hGeomR : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (F : Finset (EssentialSimpleFreeClass X))
    (hfill : ∀ a, ∃ b ∈ F, 0 < geometricIntersectionNumber R hg hR hGeomR a b)
    (a : EssentialSimpleFreeClass X) (t : TeichmullerSpace.{0,0} R) :
    (markedLengthSpectrum R hg hR t a : ℝ) ≤
      2 * ((∑ b ∈ F, (geometricIntersectionNumber R hg hR hGeomR a b : ℝ)) + 1) *
        (∑ b ∈ F, (markedLengthSpectrum R hg hR t b : ℝ)) := by
  classical
  obtain ⟨m, rfl⟩ := Quotient.exists_rep t
  change (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) a : ℝ) ≤
    2 * ((∑ b ∈ F, (geometricIntersectionNumber R hg hR hGeomR a b : ℝ)) + 1) *
      (∑ b ∈ F, (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) b : ℝ))
  let e := m.marking.toHomeomorph
  let E := essentialSimpleFreeClassEquiv e
  have hS : m.surface.HasGenus g := by
    obtain ⟨u⟩ := hR
    exact ⟨e.symm.trans u⟩
  let hGeomS := closedCurveIntersectionGeometry m.surface hg hS
  let M := m.geodesicLengthModel R hg hR
  let Fm := F.image E
  let ℓ : EssentialSimpleFreeClass m.carrier → ℝ := fun b =>
    (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) (E.symm b) : ℝ)
  have hfillm : ∀ b, ∃ c ∈ Fm,
      0 < geometricIntersectionNumber m.surface hg hS hGeomS b c :=
    finite_intersection_filling_homeomorph R m.surface hg hR hS hGeomR hGeomS e F hfill
  have hlen (q : OriginalClosedGeodesic M)
      (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → m.carrier))
      (c : EssentialSimpleCircle m.carrier) (hc : range c.val = range q.curve) :
      ℓ c.freeClass = q.length.toReal :=
    markedLengthSpectrum_inverse_marking_geodesic R hg hR m M q hq c hc
  have H := hBound m.carrier m.surface hS hGeomS M Fm hfillm ℓ hlen (E a)
  have hsumLength : (∑ b ∈ Fm, ℓ b) =
      ∑ b ∈ F, (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) b : ℝ) := by
    change (∑ b ∈ F.image E, ℓ b) = _
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro b _
      exact congrArg (fun c => (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) c : ℝ))
        (E.symm_apply_apply b)
    · intro b _ c _ hbc
      exact E.injective hbc
  have hsumIntersection :
      (∑ b ∈ Fm, (geometricIntersectionNumber m.surface hg hS hGeomS (E a) b : ℝ)) =
        ∑ b ∈ F, (geometricIntersectionNumber R hg hR hGeomR a b : ℝ) := by
    change (∑ b ∈ F.image E, (geometricIntersectionNumber m.surface hg hS hGeomS (E a) b : ℝ)) = _
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro b _
      exact congrArg Nat.cast (geometricIntersectionNumber_homeomorph R m.surface hg hR hS
        hGeomR hGeomS e a b)
    · intro b _ c _ hbc
      exact E.injective hbc
  change ℓ (E a) ≤ _ at H
  rw [hsumLength, hsumIntersection] at H
  simpa only [ℓ, E.symm_apply_apply] using H

/-- One finite source family controls every marked coordinate, with a
nonnegative explicit constant independent of the marked point. No
nonemptiness hypothesis on the chosen finite family is needed. -/
theorem exists_markedLengthSpectrum_finite_domination_of_geometric_bound
    (hBound : FillingLengthBoundInGenus g hg) :
    ∃ F : Finset (EssentialSimpleFreeClass X),
      ∀ a, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : TeichmullerSpace.{0,0} R,
        (markedLengthSpectrum R hg hR t a : ℝ) ≤
          C * ∑ b ∈ F, (markedLengthSpectrum R hg hR t b : ℝ) := by
  let hGeomR := closedCurveIntersectionGeometry R hg hR
  obtain ⟨F, hfill⟩ := exists_finite_intersection_filling_system R hg hR hGeomR
  refine ⟨F, fun a => ⟨2 * ((∑ b ∈ F, (geometricIntersectionNumber R hg hR hGeomR a b : ℝ)) + 1),
    by positivity, ?_⟩⟩
  exact markedLengthSpectrum_le_filling_sum_of_geometric_bound R hg hR hBound hGeomR F hfill a

end LowDimensionalTopology.Geometry.Teichmuller
