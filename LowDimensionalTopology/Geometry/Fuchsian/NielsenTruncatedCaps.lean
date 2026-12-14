module
public import LowDimensionalTopology.Geometry.Fuchsian.NielsenPuncturedCapComplement
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FinitePointDiscNeighborhoods
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ThreeSphericalDiscsProved
import all LowDimensionalTopology.Geometry.Surfaces.Topology.ThreeSphericalDiscsProved

/-! Actual finite cusp neighbourhood discs extend the unchanged physical
Nielsen caps to a closed-disc family indexed by every original end. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Complex.UnitDisc
namespace LowDimensionalTopology.Geometry.Fuchsian
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation Surfaces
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
local notation "mark" => nielsenCappedEndLabel hD hNE hFG hfin w hwD hwN J hc hv S hr

/-- The cusp discs contain their specified actual cusp marks, remain
disjoint from every original cap, and count the original ends individually. -/
theorem exists_nielsen_truncated_caps (hW : GraphMinor.Surface.IsClosedSurface W) :
    ∃ B : Ends → Set W,
      (∀ b, GraphMinor.Surface.IsClosedDisc (B b)) ∧
      Pairwise (fun b c => Disjoint (B b) (B c)) ∧
      (∀ b, mark b ∈ B b) ∧
      (∀ c, cusp c ∈ interior (B (Sum.inl c))) ∧
      (∀ f : A, B (Sum.inr f) = range (cap f)) ∧
      (caps ∪ range cusp) ⊆ ⋃ b, B b := by
  classical
  let := hW.2.1
  let : Finite (FuchsianCyclicConjugacyClasses P.asFuchsianDisc .parabolic) :=
    finite_sided_polygon_parabolic_classes_finite hD hfin
  have hclosed : IsClosed caps := isClosed_iUnion_of_finite fun f =>
    (isCompact_range (nielsenActualCapDisc_isClosedEmbedding hD hNE hFG hfin w hwD hwN J hc hv f).continuous).isClosed
  have hcusp (c : FuchsianCyclicConjugacyClasses P.asFuchsianDisc .parabolic) : cusp c ∈ capsᶜ := by
    intro hcap
    obtain ⟨f, hf⟩ := mem_iUnion.mp hcap
    exact nielsenCappedActualCuspPoint_not_capDisc hD hNE hFG hfin w hwD hwN J hc hv S hr c f hf
  obtain ⟨small, hsmall, hpsmall, hsubsmall, hdissmall⟩ := exists_disjoint_closed_disc_neighborhoods hW cusp
    (nielsenCappedActualCuspPoint_injective hD hNE hFG hfin w hwD hwN J hc hv S hr)
    capsᶜ hclosed.isOpen_compl hcusp
  let B : Ends → Set W := Sum.elim small (fun f => range (cap f))
  have hmix (c : FuchsianCyclicConjugacyClasses P.asFuchsianDisc .parabolic) (f : A) :
      Disjoint (small c) (range (cap f)) := disjoint_left.mpr fun _ hx hy =>
    hsubsmall c hx (mem_iUnion.mpr ⟨f, hy⟩)
  refine ⟨B, ?_, ?_, ?_, hpsmall, fun _ => rfl, ?_⟩
  · intro b
    cases b with
    | inl c => exact hsmall c
    | inr f =>
      exact ⟨graphMinorClosedDiscHomeomorph.trans
        (nielsenActualCapDisc_isClosedEmbedding hD hNE hFG hfin w hwD hwN J hc hv f).isEmbedding.toHomeomorph⟩
  · intro b c hbc
    cases b with
    | inl b =>
      cases c with
      | inl c => exact hdissmall (fun h => hbc (congrArg Sum.inl h))
      | inr f => exact hmix b f
    | inr f =>
      cases c with
      | inl c => exact (hmix c f).symm
      | inr g =>
        change Disjoint (range (cap f)) (range (cap g))
        rw [nielsenActualCapDisc_range hD hNE hFG hfin w hwD hwN J hc hv f,
          nielsenActualCapDisc_range hD hNE hFG hfin w hwD hwN J hc hv g]
        exact nielsenCappedClosedCap_pairwise_disjoint hD hNE hFG hfin w hwD hwN J hc hv
          (fun h => hbc (congrArg Sum.inr h))
  · intro b
    cases b with
    | inl c => exact interior_subset (hpsmall c)
    | inr f => exact mem_range_self 0
  · intro y hy
    rcases hy with hy | ⟨c, rfl⟩
    · obtain ⟨f, hf⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨Sum.inr f, hf⟩
    · exact mem_iUnion.mpr ⟨Sum.inl c, interior_subset (hpsmall c)⟩

end LowDimensionalTopology.Geometry.Fuchsian
