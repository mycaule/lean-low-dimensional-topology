module
public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreCappedComplement

/-! The actual open Nielsen core is the complement of the actual closed
caps and the actual cusp marks in the same capped realization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Complex.UnitDisc
namespace LowDimensionalTopology.Geometry.Fuchsian
open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation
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

/-- All actual cusp points are retained as punctures in the precise
cap-complement description; no vanishing cusp-count assumption is used. -/
theorem nielsenOpenCoreCappedEmbedding_range_with_cusps :
    range Eopen = (caps ∪ range cusp)ᶜ := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩ hy
    rcases hy with hcap | hcusp
    · have hf := (nielsenWholeCoreCappedEmbedding_mem_caps_iff hD hNE hFG hfin w hwD hwN J hc hv S hr
        ⟨q.val, threeBoundaryOpenCore_subset_closed P hNE q.property⟩).mp hcap
      rw [(isOpen_threeBoundaryOpenCore P hNE).frontier_eq] at hf
      exact hf.2 q.property
    · have he : Eopen q ∈ range E :=
        ⟨⟨q.val, threeBoundaryOpenCore_subset_closed P hNE q.property⟩, rfl⟩
      rw [nielsenWholeCoreCappedEmbedding_range hD hNE hFG hfin w hwD hwN J hc hv S hr] at he
      exact he.2 hcusp
  · intro hy
    have hycap : y ∉ caps := fun h => hy (Or.inl h)
    have hycusp : y ∉ range cusp := fun h => hy (Or.inr h)
    have hyfirst : y ∈ range first := by
      by_contra hn
      have ho : y ∈ ⋃ f : A,
          range (nielsenCappedFaceInterior hD hNE hFG hfin w hwD hwN J hc hv f.val) := by
        rw [← nielsenCappedFirstFace_complement_eq hD hNE hFG hfin w hwD hwN J hc hv]
        exact hn
      obtain ⟨f, z, hz⟩ := mem_iUnion.mp ho
      exact hycap (mem_iUnion.mpr ⟨f, Hyperbolic.discToClosedModel z, hz⟩)
    have hyE : y ∈ range E := by
      rw [nielsenWholeCoreCappedEmbedding_range hD hNE hFG hfin w hwD hwN J hc hv S hr]
      exact ⟨hyfirst, hycusp⟩
    obtain ⟨q, hq⟩ := hyE
    have hU : q.val ∈ threeBoundaryOpenCore P hNE := by
      by_contra hn
      have hf : q.val ∈ frontier (threeBoundaryOpenCore P hNE) := by
        rw [(isOpen_threeBoundaryOpenCore P hNE).frontier_eq, closure_threeBoundaryOpenCore]
        exact ⟨q.property, hn⟩
      exact hycap (hq ▸ (nielsenWholeCoreCappedEmbedding_mem_caps_iff hD hNE hFG hfin w hwD hwN J hc hv S hr q).mpr hf)
    exact ⟨⟨q.val, hU⟩, hq⟩

/-- The exact open-core homeomorphism includes arbitrary actual cusp ends. -/
def nielsenOpenCorePuncturedCapComplementHomeomorph :
    threeBoundaryOpenCore P hNE ≃ₜ ↥((caps ∪ range cusp)ᶜ) :=
  (nielsenOpenCoreCappedEmbedding_isEmbedding hD hNE hFG hfin w hwD hwN J hc hv S hr).toHomeomorph.trans
    (Homeomorph.setCongr (nielsenOpenCoreCappedEmbedding_range_with_cusps
      hD hNE hFG hfin w hwD hwN J hc hv S hr))

end LowDimensionalTopology.Geometry.Fuchsian
