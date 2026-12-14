module
public import LowDimensionalTopology.Geometry.Fuchsian.NielsenTruncatedCaps
public import LowDimensionalTopology.Geometry.Fuchsian.NielsenCapPeripheralGeometry
public import LowDimensionalTopology.Geometry.Surfaces.Topology.CappedPeripheralClassification
public import LowDimensionalTopology.Geometry.Fuchsian.NielsenPeripheralGenusZero
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutNielsenSignature

/-! A finitely generated torsion-free actual Nielsen model with no simple
closed geodesic in its open core is a genuine three-ended genus-zero model. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Fuchsian
open LeanEval.Topology.ClassificationOfSurfaces Surfaces Hyperbolic Mobius MeasureTheory

/-- Positive actual Nielsen area forces at least three total ends in an
elliptic-free genus-zero model, allowing any number of cusp ends. -/
theorem HasNielsenFuchsianSignature.ends_ge_three_of_genus_zero
    {H : Subgroup complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
    {hNE : DiscreteGroups.IsNonElementary H} {hFG : H.FG} {s t : ℕ}
    (h : HasNielsenFuchsianSignature P hNE hFG 0 [] s t) : 3 ≤ s + t := by
  obtain ⟨w, hw, _hwN⟩ := exists_dirichlet_center_in_nielsenCore P hNE
  have hD := dirichletDomain_fundamental P w hw
  have hpos := ENNReal.toReal_pos
    (ne_of_gt (finitelyGenerated_nielsenCoreArea_pos P hNE hFG hD))
    (finitelyGenerated_nielsenCoreArea_ne_top P hNE hFG hD)
  rw [h.area hD] at hpos
  simp only [Nat.cast_zero, mul_zero, List.map_nil, List.sum_nil, add_zero, zero_sub] at hpos
  have hreal : (2 : ℝ) < (s : ℝ) + t := by nlinarith [Real.pi_pos]
  have hnat : 2 < s + t := by exact_mod_cast hreal
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The same original signature has genus zero and exactly three total
cusp and geodesic-boundary ends when no interior simple geodesic exists. -/
theorem HasNielsenFuchsianSignature.genus_ends_of_no_interior_simple_geodesic
    {H : Subgroup complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
    {hNE : DiscreteGroups.IsNonElementary H} {hFG : H.FG} {g s t : ℕ}
    (hSig : HasNielsenFuchsianSignature P hNE hFG g [] s t)
    (hno : ∀ f ∈ H, f ≠ 1 → ¬ MobiusElliptic f)
    (hmax : ∀ q : OriginalClosedGeodesic (threeBoundaryQuotientModel P hno),
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → _) →
        ¬ range q.curve ⊆ threeBoundaryOpenCore P hNE) : g = 0 ∧ s + t = 3 := by
  classical
  have hSigKeep := hSig
  obtain ⟨w, hw, hwN, J, hc, hv, n, support, hr, hg, _ho, hp, ht⟩ := hSig
  let hD := dirichletDomain_isConvexFuchsianPolygon P w hw
  let hfin := finitelyGenerated_dirichlet_sides_finite P hNE hFG w hw
  let hwD := dirichletDomain_center_mem P w hw
  let Pcap := nielsenCappedPresentation hD hNE hFG hfin w hwD hwN J hc hv
  let W := Pcap.PolygonalRealization (nielsenCappedPresentation_valid hD hNE hFG hfin w hwD hwN J hc hv)
  let capIndex := {f : Pcap.Face // f ≠ nielsenCappedOriginalFace hD hNE hFG hfin w hwD hwN J hc hv}
  let cap := nielsenActualCapDisc hD hNE hFG hfin w hwD hwN J hc hv
  let cusp := nielsenCappedActualCuspPoint hD hNE hFG hfin w hwD hwN J hc hv support hr
  let Ends := FuchsianCyclicConjugacyClasses P.asFuchsianDisc FuchsianCyclicKind.parabolic ⊕ capIndex
  let mark := nielsenCappedEndLabel hD hNE hFG hfin w hwD hwN J hc hv support hr
  have hW : GraphMinor.Surface.IsClosedSurface W := hg.graphMinorClosedSurface
  let Rg := closedRiemannSurfaceOfGenus g
  let eW : W ≃ₜ GenusSurfaceCarrier g := hg.some.trans (genusSurfaceHomeomorph g).symm
  let := Rg.connectedSpace
  let : ConnectedSpace W := eW.symm.surjective.connectedSpace eW.symm.continuous
  let : Finite (FuchsianCyclicConjugacyClasses P.asFuchsianDisc .parabolic) :=
    finite_sided_polygon_parabolic_classes_finite hD hfin
  let : Fintype Ends := Fintype.ofFinite Ends
  let index : Fin (Fintype.card Ends) ≃ Ends := (Fintype.equivFin Ends).symm
  obtain ⟨B, hB, hBdis, hBmark, hBcusp, hBcap, hBcover⟩ :=
    exists_nielsen_truncated_caps hD hNE hFG hfin w hwD hwN J hc hv support hr hW
  let caps (i : Fin (Fintype.card Ends)) := B (index i)
  let points (i : Fin (Fintype.card Ends)) := mark (index i)
  have hcaps (i : Fin (Fintype.card Ends)) : GraphMinor.Surface.IsClosedDisc (caps i) := hB (index i)
  have hcapsdis : Pairwise (fun i j : Fin (Fintype.card Ends) => Disjoint (caps i) (caps j)) :=
    fun _ _ hij => hBdis (fun h => hij (index.injective h))
  have hpoints (i : Fin (Fintype.card Ends)) : points i ∈ caps i := hBmark (index i)
  have hcover : (⋃ f : capIndex, range (cap f)) ∪ range cusp ⊆ ⋃ i, caps i := by
    intro y hy
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hBcover hy)
    obtain ⟨i, rfl⟩ := index.surjective b
    exact mem_iUnion.mpr ⟨i, hb⟩
  obtain ⟨F, hFi, hmiss, hFclosed, hFopen, hFfront⟩ :=
    exists_nielsen_whole_quotient_capped_map hD hNE hFG hfin w hwD hwN J hc hv support hr
  let Z : Set W := (⋃ i, caps i)ᶜ
  have hZ : Z ⊆ range F := by
    intro y hy
    have hyopen : y ∈ range (nielsenOpenCoreCappedEmbedding hD hNE hFG hfin w hwD hwN J hc hv support hr) := by
      rw [nielsenOpenCoreCappedEmbedding_range_with_cusps]
      exact fun h => hy (hcover h)
    obtain ⟨u, hu⟩ := hyopen
    exact ⟨u.val, (hFopen u).trans hu⟩
  let U := F ⁻¹' Z
  let f : U → Z := fun u => ⟨F u.val, u.property⟩
  have hfe : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp
    (hFi.comp IsEmbedding.subtypeVal)
  have hfs : Function.Surjective f := by
    intro z
    obtain ⟨u, hu⟩ := hZ z.property
    have huU : u ∈ U := by
      change F u ∈ Z
      rw [hu]
      exact z.property
    exact ⟨⟨u, huU⟩, Subtype.ext hu⟩
  let E : U ≃ₜ Z := hfe.toHomeomorphOfSurjective hfs
  have hEF (u : U) : F u.val = (E u).val := rfl
  have hperipheral : ∀ c : EssentialSimpleCircle (MobiusDomainQuotient P.domain), range c.val ⊆ U →
      ∃ d : C(Circle, MobiusDomainQuotient P.domain), c.val.Homotopic d ∧
        ∃ i : Fin (Fintype.card Ends), range (F.comp d) ⊆ caps i := by
    intro c _hcU
    obtain ⟨d, hcd, b, hb⟩ := nielsen_simple_circles_cap_peripheral_of_no_interior_geodesic
      hD hNE hFG hfin w hwD hwN J hc hv support hr hno F hFclosed hFfront B hBcusp hBcap hmax c
    refine ⟨d, hcd, index.symm b, ?_⟩
    simpa only [caps, index.apply_symm_apply] using hb
  have hzero : g = 0 := capped_genus_eq_zero_of_cap_peripheral_simple_circles hg hW
    (Fintype.card Ends) caps hcaps hcapsdis U E F hEF hperipheral
  have hg0 : HasTopologicalGenus W 0 := hzero ▸ hg
  have hsphere : GraphMinor.Surface.IsSphere W := by
    let e : OnePoint GraphMinor.Surface.EuclideanPlane ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      onePointEquivSphereOfFinrankEq (by simp)
    exact ⟨hg0.some.trans e.symm⟩
  have hpMiss (i : Fin (Fintype.card Ends)) : points i ∉ range F := by
    rintro ⟨x, hx⟩
    apply hmiss x
    rw [hx, ← nielsenCappedEndLabel_range hD hNE hFG hfin w hwD hwN J hc hv support hr]
    exact mem_range_self (index i)
  have hcount : Fintype.card Ends ≤ 3 :=
    capped_sphere_cap_count_le_three_of_cap_peripheral_simple_circles hW hsphere
      (Fintype.card Ends) caps hcaps hcapsdis points hpoints U E F hFi hpMiss hEF hperipheral
  have hcard : Fintype.card Ends = s + t := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (FuchsianCyclicConjugacyClasses P.asFuchsianDisc .parabolic ⊕ capIndex) = _
    rw [Nat.card_sum, ← hp, nielsenCappedCapFaceCount_eq hD hNE hFG hfin w hwD hwN J hc hv, ← ht]
  refine ⟨hzero, le_antisymm (hcard ▸ hcount) ?_⟩
  have hSig0 : HasNielsenFuchsianSignature P hNE hFG 0 [] s t := hzero ▸ hSigKeep
  exact hSig0.ends_ge_three_of_genus_zero

/-- The original group, its actual signature, and absence of an interior
simple geodesic give a genuine generalized three-ended pants signature. -/
theorem exists_generalizedPantsSignature_of_no_interior_simple_geodesic
    {H : Subgroup complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (hFG : H.FG)
    (hno : ∀ f ∈ H, f ≠ 1 → ¬ MobiusElliptic f)
    (hmax : ∀ q : OriginalClosedGeodesic (threeBoundaryQuotientModel P hno),
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → _) →
        ¬ range q.curve ⊆ threeBoundaryOpenCore P hNE) :
    ∃ s t : ℕ, HasNielsenFuchsianSignature P hNE hFG 0 [] s t ∧ s + t = 3 := by
  obtain ⟨g, orders, s, t, hSig⟩ := finitelyGenerated_hasNielsenFuchsianSignature P hNE hFG
  have horders : orders = [] := hSig.orders_eq_nil_of_no_elliptic
    (fun f hf he => hno f hf he.1 he)
  subst orders
  obtain ⟨hzero, hends⟩ := hSig.genus_ends_of_no_interior_simple_geodesic hno hmax
  subst g
  exact ⟨s, t, hSig, hends⟩

end LowDimensionalTopology.Geometry.Fuchsian
