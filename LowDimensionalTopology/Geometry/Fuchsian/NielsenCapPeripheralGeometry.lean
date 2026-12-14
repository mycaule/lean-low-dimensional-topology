module
public import LowDimensionalTopology.Geometry.Fuchsian.NielsenParabolicRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.EssentialCircleGeodesicOrParabolic
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCoreDichotomy

/-! The absence of an interior simple geodesic forces every actual simple
class to have a cap-valued representative on the unchanged whole quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane Complex.UnitDisc
namespace LowDimensionalTopology.Geometry.Fuchsian
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation Surfaces Hyperbolic Mobius
open LowDimensionalTopology.Geometry.Teichmuller
variable {H : Subgroup Mobius.complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
  {D : Set P.domain.carrier} (hD : IsConvexFuchsianPolygon P D)
  (hNE : DiscreteGroups.IsNonElementary H) (hFG : H.FG)
  (hfin : {T : Set P.domain.carrier | IsFuchsianPolygonSide P D T}.Finite)
  (w : P.domain.carrier) (hwD : w ∈ D) (hwN : w ∈ fuchsianNielsenCore P hNE)
  (J : Moise.PolygonalCircle)
  (hc : J.carrier = Polygon.discPolygonKleinPlane ''
    (⋃ s : NielsenBoundarySide hD hNE, s.carrier))
  (hv : ∀ p, J.IsVertexPoint p ↔ p ∈ Polygon.discPolygonKleinPlane ''
    nielsenCanonicalBoundaryMarks hD hNE hFG)
  {n : ℕ} (S : Polygon.CyclicDiscPolygonSupportData n)
  (hr : S.toCenteredData.kleinRegion =
    fuchsianPolygonCompactKlein P (D ∩ fuchsianNielsenCore P hNE))
local notation "Pcap" => nielsenCappedPresentation hD hNE hFG hfin w hwD hwN J hc hv
local notation "valid" => nielsenCappedPresentation_valid hD hNE hFG hfin w hwD hwN J hc hv
local notation "W" => FiniteCyclicPresentation.PolygonalRealization (Pcap) (valid)
local notation "A" => {f : FiniteCyclicPresentation.Face (Pcap) //
  f ≠ nielsenCappedOriginalFace hD hNE hFG hfin w hwD hwN J hc hv}
local notation "C" => NielsenCyclicBoundaryClasses hD hNE hFG hfin w hwD hwN J hc hv
local notation "E" => nielsenWholeCoreCappedEmbedding hD hNE hFG hfin w hwD hwN J hc hv S hr
local notation "first" => nielsenCappedOriginalModelPoint hD hNE hFG hfin w hwD hwN J hc hv
local notation "cap" => nielsenActualCapDisc hD hNE hFG hfin w hwD hwN J hc hv
local notation "clock" => nielsenCappedCapClock hD hNE hFG hfin w hwD hwN J hc hv
local notation "qclock" => nielsenCappedOriginalQuotientClock hD hNE hFG hfin w hwD hwN J hc hv S hr
local notation "clockCore" => nielsenCappedQuotientClockInCore hD hNE hFG hfin w hwD hwN J hc hv S hr
local notation "cycle" => nielsenProjectedBoundaryCycle hD hNE hFG hfin w hwD hwN J hc hv
local notation "capCycle" => nielsenCappedCapCycle hD hNE hFG hfin w hwD hwN J hc hv
local notation "caps" => ⋃ f : A, range (cap f)


local notation "Eopen" => nielsenOpenCoreCappedEmbedding hD hNE hFG hfin w hwD hwN J hc hv S hr
local notation "cusp" => nielsenCappedActualCuspPoint hD hNE hFG hfin w hwD hwN J hc hv S hr



local notation "Ends" => FuchsianCyclicConjugacyClasses P.asFuchsianDisc FuchsianCyclicKind.parabolic ⊕ A

/-- Both parabolic and hyperbolic actual simple classes become peripheral
to one of the actual individually labelled capped ends. -/
theorem nielsen_simple_circles_cap_peripheral_of_no_interior_geodesic
    (hno : ∀ f ∈ H, f ≠ 1 → ¬ MobiusElliptic f)
    (F : C(MobiusDomainQuotient P.domain, W))
    (hF : ∀ x : threeBoundaryClosedCore P hNE, F x.val = E x)
    (hfront : ∀ d : C(Circle, MobiusDomainQuotient P.domain),
      range d ⊆ frontier (threeBoundaryOpenCore P hNE) →
        ∃ f : A, range (F.comp d) ⊆ range (cap f))
    (B : Ends → Set W)
    (hcusps : ∀ c, cusp c ∈ interior (B (Sum.inl c)))
    (hbound : ∀ f : A, B (Sum.inr f) = range (cap f))
    (hmax : ∀ q : OriginalClosedGeodesic (threeBoundaryQuotientModel P hno),
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → _) →
        ¬ range q.curve ⊆ threeBoundaryOpenCore P hNE)
    (c : EssentialSimpleCircle (MobiusDomainQuotient P.domain)) :
    ∃ d : C(Circle, MobiusDomainQuotient P.domain), c.val.Homotopic d ∧
      ∃ b : Ends, range (F.comp d) ⊆ B b := by
  let N := threeBoundaryQuotientModel P hno
  let := (threeBoundaryQuotientRiemannSurface P).toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  rcases essential_circle_parabolic_or_simple_geodesic N hp c with hpar | hgeo
  · obtain ⟨A₀, hAΓ, hpar, hcov⟩ := hpar
    obtain ⟨k, hk⟩ := nielsen_parabolic_circle_representative_near_cusp
      hD hNE hFG hfin w hwD hwN J hc hv S hr hno hp F hF c.val A₀ hAΓ hpar hcov
    obtain ⟨d, hcd, hd⟩ := hk (interior (B (Sum.inl k))) isOpen_interior (hcusps k)
    exact ⟨d, hcd, Sum.inl k, hd.trans interior_subset⟩
  · obtain ⟨q, hq, hfree⟩ := hgeo
    have hqfront : range q.curve ⊆ frontier (threeBoundaryOpenCore P hNE) :=
      (q.subset_openCore_or_frontier P hNE hno).resolve_left (hmax q hq)
    obtain ⟨d, hd, hdfree⟩ := q.exists_essentialSimpleCircle_general hq
    have hhom : c.val.Homotopic d.val :=
      (circleRepresentativeLoop_freelyHomotopic_iff c.val d.val).mp
        (LiZhongQC.s30b_fh_trans hfree (LiZhongQC.s30b_fh_symm hdfree))
    obtain ⟨f, hf⟩ := hfront d.val (hd ▸ hqfront)
    refine ⟨d.val, hhom, Sum.inr f, ?_⟩
    rw [hbound f]
    exact hf

end LowDimensionalTopology.Geometry.Fuchsian
