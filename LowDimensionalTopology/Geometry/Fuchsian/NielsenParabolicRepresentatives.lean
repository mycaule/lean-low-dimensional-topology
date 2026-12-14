module
public import LowDimensionalTopology.Geometry.Fuchsian.NielsenWholeCappedMap
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ParabolicCuspRepresentative

/-! Actual parabolic free classes have representatives inside arbitrarily
small neighbourhoods of their same capped Nielsen cusp mark. -/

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


local notation "Jcore" => nielsenCompletedCoreCappedEmbedding hD hNE hFG hfin w hwD hwN J hc hv S hr

set_option backward.isDefEq.respectTransparency false in
/-- The completion representative theorem is transported through the
actual completed-core embedding into the same actual capped surface. -/
theorem nielsen_parabolic_circle_representative_near_cusp
    (hno : ∀ f ∈ H, f ≠ 1 → ¬ MobiusElliptic f)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := (threeBoundaryQuotientRiemannSurface P).toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ (threeBoundaryQuotientModel P hno).halfPlaneCover)
    (F : C(MobiusDomainQuotient P.domain, W))
    (hF : ∀ x : threeBoundaryClosedCore P hNE, F x.val = E x)
    (c : C(Circle, MobiusDomainQuotient P.domain))
    (A₀ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A₀ ∈ Γ)
    (hpar : MobiusParabolic (realSLMobius A₀))
    (hcov : LiZhongQC.Covers (threeBoundaryQuotientModel P hno).halfPlaneCover A₀
      (circleRepresentativeLoop c)) :
    ∃ k : FuchsianCyclicConjugacyClasses P.asFuchsianDisc .parabolic,
      ∀ O : Set W, IsOpen O → cusp k ∈ O →
        ∃ d : C(Circle, MobiusDomainQuotient P.domain), c.Homotopic d ∧ range (F.comp d) ⊆ O := by
  obtain ⟨k, hk⟩ := exists_parabolic_cusp_representative P hno hp c A₀ hAΓ hpar hcov
  refine ⟨k, ?_⟩
  intro O hO hkO
  have hJ : Continuous Jcore :=
    (nielsenCompletedCoreCappedEmbedding_isClosedEmbedding hD hNE hFG hfin w hwD hwN J hc hv S hr).continuous
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp (hO.preimage hJ)
  let p := fuchsianCuspCompletionPoint P.asFuchsianDisc k
  have hpCore : p ∈ nielsenCompletedCoreSet P hNE := Or.inr ⟨k, rfl⟩
  have hpV : p ∈ V := by
    have h : (⟨p, hpCore⟩ : nielsenCompletedCoreSet P hNE) ∈ Jcore ⁻¹' O := hkO
    rwa [← hV] at h
  have hpN : V ∩ interior (nielsenCompletedCoreSet P hNE) ∈ 𝓝 p :=
    (hVo.inter isOpen_interior).mem_nhds
      ⟨hpV, nielsenCompletedCoreSet_cusp_mem_interior P hNE k⟩
  obtain ⟨d, hcd, hd⟩ := hk _ hpN
  refine ⟨d, hcd, ?_⟩
  rintro _ ⟨t, rfl⟩
  have ht := hd (mem_image_of_mem (fuchsianCuspCompletionOld P.asFuchsianDisc) (mem_range_self t))
  have hcore : d t ∈ threeBoundaryClosedCore P hNE := by
    have hOld := (nielsenCompletedCore_old_iff hNE
      (fuchsianCuspCompletionOld P.asFuchsianDisc (d t))).mp
      ⟨interior_subset ht.2, mem_range_self (d t)⟩
    obtain ⟨x, hx, he⟩ := hOld
    have hxd : x = d t := (fuchsianCuspCompletionOld_isOpenEmbedding P.asFuchsianDisc).injective he
    exact hxd ▸ hx
  have hJt : Jcore ⟨fuchsianCuspCompletionOld P.asFuchsianDisc (d t), interior_subset ht.2⟩ ∈ O := by
    change (⟨fuchsianCuspCompletionOld P.asFuchsianDisc (d t), interior_subset ht.2⟩ :
      nielsenCompletedCoreSet P hNE) ∈ Jcore ⁻¹' O
    rw [← hV]
    exact ht.1
  have he : F (d t) = Jcore
      ⟨fuchsianCuspCompletionOld P.asFuchsianDisc (d t), interior_subset ht.2⟩ := hF ⟨d t, hcore⟩
  exact he.symm ▸ hJt

end LowDimensionalTopology.Geometry.Fuchsian
