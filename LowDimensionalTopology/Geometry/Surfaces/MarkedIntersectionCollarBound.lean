module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedFillingLengthTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.MaximalFillingIntersection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicCrossing

/-! The actual crossing collar inequality in every original marked length spectrum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Any length function retaining the actual simple geodesic lengths
satisfies the collar product inequality for positively intersecting classes. -/
theorem simple_length_function_collar_product
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (ℓ : EssentialSimpleFreeClass X → ℝ)
    (hlen : ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∀ c : EssentialSimpleCircle X, range c.val = range q.curve → ℓ c.freeClass = q.length.toReal)
    (a b : EssentialSimpleFreeClass X)
    (hpos : 0 < geometricIntersectionNumber R hg hR hGeom a b) :
    1 ≤ Real.sinh (ℓ a / 2) * Real.sinh (ℓ b / 2) := by
  let := R.t2Space
  obtain ⟨q, c, hq, hc, hca⟩ := choose_simple_representative R hg hR M a
  obtain ⟨r, d, hr, hd, hdb⟩ := choose_simple_representative R hg hR M b
  have hla : ℓ a = q.length.toReal := by simpa only [hca] using hlen q hq c hc
  have hlb : ℓ b = r.length.toReal := by simpa only [hdb] using hlen r hr d hd
  have hne : range q.curve ≠ range r.curve := by
    intro he
    have hab : a = b := hca.symm.trans
      ((c.freeClass_eq_of_range_eq d (hc.trans (he.trans hd.symm))).trans hdb)
    rw [hab, geometricIntersectionNumber_self R hg hR hGeom] at hpos
    exact hpos.false
  have hcount := q.intersection_ncard_eq_geometricIntersectionNumber R hg hR hGeom
    r hq hr hne c d hc hd
  rw [hca, hdb] at hcount
  have hcross : ¬ Disjoint (range q.curve) (range r.curve) := by
    intro hdis
    rw [Set.disjoint_iff_inter_eq_empty.mp hdis, Set.ncard_empty] at hcount
    exact hpos.ne' hcount.symm
  rw [hla, hlb]
  exact q.crossing_length_product r hne hcross

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- Positive original geometric intersection gives the actual collar
product inequality on every marked target in the same original marking. -/
theorem markedLengthSpectrum_collar_product
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (a b : EssentialSimpleFreeClass X)
    (hpos : 0 < geometricIntersectionNumber R hg hR hGeom a b)
    (t : TeichmullerSpace.{0, 0} R) :
    1 ≤ Real.sinh ((markedLengthSpectrum R hg hR t a : ℝ) / 2) *
      Real.sinh ((markedLengthSpectrum R hg hR t b : ℝ) / 2) := by
  obtain ⟨m, rfl⟩ := Quotient.exists_rep t
  change 1 ≤ Real.sinh ((markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) a : ℝ) / 2) *
    Real.sinh ((markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) b : ℝ) / 2)
  let e := m.marking.toHomeomorph
  let E := essentialSimpleFreeClassEquiv e
  have hS : m.surface.HasGenus g := by
    obtain ⟨u⟩ := hR
    exact ⟨e.symm.trans u⟩
  let hGeomS := closedCurveIntersectionGeometry m.surface hg hS
  let M := m.geodesicLengthModel R hg hR
  let ℓ : EssentialSimpleFreeClass m.carrier → ℝ := fun c =>
    (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) (E.symm c) : ℝ)
  have hlen (q : OriginalClosedGeodesic M)
      (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → m.carrier))
      (c : EssentialSimpleCircle m.carrier) (hc : range c.val = range q.curve) :
      ℓ c.freeClass = q.length.toReal :=
    markedLengthSpectrum_inverse_marking_geodesic R hg hR m M q hq c hc
  have hposS : 0 < geometricIntersectionNumber m.surface hg hS hGeomS (E a) (E b) := by
    rw [geometricIntersectionNumber_homeomorph R m.surface hg hR hS hGeom hGeomS e]
    exact hpos
  simpa only [ℓ, E.symm_apply_apply] using
    simple_length_function_collar_product m.surface hg hS hGeomS M ℓ hlen (E a) (E b) hposS

end LowDimensionalTopology.Geometry.Teichmuller
