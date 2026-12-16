/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

The ambient finite disc matching is the existing credited Lean Pool port
of MohammadTaghi Hajiaghayi and Mahdi JafariRaviz's construction, used via
ThreeSphericalDiscsProved; its copyright and fixed source are retained there.
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreClassification
public import LowDimensionalTopology.Geometry.Fuchsian.NielsenWholeCappedMap
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsBoundaryComponents

/-! The actual compact closed Nielsen pants core has the closed planar
pants type with ANY prescribed complete three-cuff labelling. The map is
restricted from the actual whole capped-surface construction and its ambient
sphere cap match; no extension of an arbitrary open homeomorphism is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped OnePoint
namespace LowDimensionalTopology.Geometry.Fuchsian
open LowDimensionalTopology.Geometry.Surfaces
open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation

private theorem compact_image_closure_eq
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : Continuous f) (U : Set A)
    (hclosed : IsClosed (f '' closure U)) :
    f '' closure U = closure (f '' U) := by
  apply subset_antisymm (image_closure_subset_closure_image hf)
  exact hclosed.closure_subset_iff.mpr (image_mono subset_closure)

private def standardPantsSphereMap : ℂ → SphericalDiscSphere :=
  fun z => Surfaces.pantsComplexSphereHomeomorph (z : Mobius.ExtendedComplex)

private theorem standardPantsSphereMap_isEmbedding : Topology.IsEmbedding standardPantsSphereMap :=
  Surfaces.pantsComplexSphereHomeomorph.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding

private theorem standardPantsSphereMap_closed_image :
    closure ((⋃ i : Fin 3, range (Surfaces.pantsStandardSphereCap i))ᶜ) =
      standardPantsSphereMap '' Surfaces.pantsClosedPlanarRegion := by
  have hclosed : IsClosed (standardPantsSphereMap '' closure Surfaces.pantsPlanarRegion) := by
    rw [Surfaces.closure_pantsPlanarRegion]
    exact (Surfaces.isCompact_pantsClosedPlanarRegion.image
      standardPantsSphereMap_isEmbedding.continuous).isClosed
  have hopen : standardPantsSphereMap '' Surfaces.pantsPlanarRegion =
      (⋃ i : Fin 3, range (Surfaces.pantsStandardSphereCap i))ᶜ := by
    have h0 := Surfaces.pantsStandardSphereCaps_compl.symm
    rw [image_image] at h0
    exact h0
  rw [← hopen]
  rw [← compact_image_closure_eq _ standardPantsSphereMap_isEmbedding.continuous _ hclosed,
    Surfaces.closure_pantsPlanarRegion]

private theorem standardPantsSphereMap_mem_cap_iff
    (z : ℂ) (hz : z ∈ Surfaces.pantsClosedPlanarRegion) (i : Fin 3) :
    standardPantsSphereMap z ∈ range (Surfaces.pantsStandardSphereCap i) ↔
      z ∈ Surfaces.pantsModelBoundaryCircle i := by
  rw [Surfaces.pantsStandardSphereCap_range]
  change Surfaces.pantsComplexSphereHomeomorph (z : Mobius.ExtendedComplex) ∈
    Surfaces.pantsComplexSphereHomeomorph '' Surfaces.pantsStandardExtendedCap i ↔ _
  rw [Surfaces.pantsComplexSphereHomeomorph.injective.mem_set_image]
  rcases hz with ⟨h₀, h₁, h₂⟩
  fin_cases i <;> simp [Surfaces.pantsStandardExtendedCap, Surfaces.pantsModelBoundaryCircle]
  all_goals constructor <;> intro h <;> linarith

set_option maxHeartbeats 1500000 in
/-- A complete original three-cuff frontier census of an actual signature
core gives a homeomorphism of its WHOLE compact closed core onto the closed
planar pants. Each prescribed original label maps to the same standard
boundary label, with no permutation or self-gluing identification omitted. -/
theorem threeBoundaryClosedCore_exists_labelled_ambient_embedding
    {H : Subgroup Mobius.complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
    {hNE : DiscreteGroups.IsNonElementary H} {hFG : H.FG}
    (h : HasNielsenFuchsianSignature P hNE hFG 0 [] 0 3)
    (C : Fin 3 → Set (Surfaces.MobiusDomainQuotient P.domain))
    (hC : Function.Injective C)
    (hcensus : range C = {T | ∃ x ∈ frontier (threeBoundaryOpenCore P hNE),
      connectedComponentIn (frontier (threeBoundaryOpenCore P hNE)) x = T}) :
    ∃ (e : threeBoundaryClosedCore P hNE ≃ₜ Surfaces.pantsClosedPlanarRegion)
      (G : C(Surfaces.MobiusDomainQuotient P.domain, Mobius.ExtendedComplex)),
      Topology.IsEmbedding G ∧
      (∀ q : threeBoundaryClosedCore P hNE, G q.val = ((e q).val : Mobius.ExtendedComplex)) ∧
      ∀ (i : Fin 3) (q : threeBoundaryClosedCore P hNE),
        q.val ∈ C i ↔ (e q).val ∈ Surfaces.pantsModelBoundaryCircle i := by
  classical
  have hcompact := isCompact_threeBoundaryClosedCore h
  obtain ⟨w, hw, hwN, J, hc, hv, n, S, hr, hg, _ho, hp, hb⟩ := h
  let hD := dirichletDomain_isConvexFuchsianPolygon P w hw
  let hfin := finitelyGenerated_dirichlet_sides_finite P hNE hFG w hw
  let hwD := dirichletDomain_center_mem P w hw
  have hf := finite_sided_polygon_parabolic_classes_finite hD hfin
  let : IsEmpty (FuchsianCyclicConjugacyClasses P.asFuchsianDisc .parabolic) :=
    (Nat.card_eq_zero.mp hp.symm).resolve_right hf.not_infinite
  let Pcap := nielsenCappedPresentation hD hNE hFG hfin w hwD hwN J hc hv
  let W := Pcap.PolygonalRealization
    (nielsenCappedPresentation_valid hD hNE hFG hfin w hwD hwN J hc hv)
  let A := {f : Pcap.Face // f ≠ nielsenCappedOriginalFace hD hNE hFG hfin w hwD hwN J hc hv}
  let capA := fun f : A => nielsenActualCapDisc hD hNE hFG hfin w hwD hwN J hc hv f
  let cycle := nielsenProjectedBoundaryCycle hD hNE hFG hfin w hwD hwN J hc hv
  let capCycle := nielsenCappedCapBoundaryCycleEquiv hD hNE hFG hfin w hwD hwN J hc hv
  let Ecore := nielsenWholeCoreCappedEmbedding hD hNE hFG hfin w hwD hwN J hc hv S hr
  let Eopen := nielsenOpenCoreCappedEmbedding hD hNE hFG hfin w hwD hwN J hc hv S hr
  have hindex (i : Fin 3) : ∃ f : A, cycle (capCycle f) = C i := by
    obtain ⟨x, hx, hxC⟩ := hcensus.le (mem_range_self i)
    rw [← nielsenProjectedBoundaryCycles_eq_openCore_frontier hD hNE hFG hfin w hwD hwN J hc hv] at hx
    obtain ⟨b, hxb⟩ := mem_iUnion.mp hx
    refine ⟨capCycle.symm b, ?_⟩
    rw [capCycle.apply_symm_apply]
    exact (nielsenProjectedBoundaryCycle_eq_connectedComponentIn hD hNE hFG hfin w hwD hwN J hc hv
      b hxb).symm.trans hxC
  choose indexFun hindexFun using hindex
  have hi : Function.Injective indexFun := by
    intro i j hij
    apply hC
    exact (hindexFun i).symm.trans ((congrArg (fun f => cycle (capCycle f)) hij).trans (hindexFun j))
  have hcard : Nat.card A = 3 :=
    (nielsenCappedCapFaceCount_eq hD hNE hFG hfin w hwD hwN J hc hv).trans hb.symm
  let index : Fin 3 ≃ A := Equiv.ofBijective indexFun
    ((Nat.bijective_iff_injective_and_card indexFun).mpr ⟨hi, (Nat.card_fin 3).trans hcard.symm⟩)
  obtain ⟨eW⟩ := Surfaces.hasTopologicalGenus_zero_iff.mp hg
  let cap : Fin 3 → Complex.UnitClosedDisc → SphericalDiscSphere := fun i z => eW (capA (index i) z)
  have hcap (i : Fin 3) : Topology.IsEmbedding (cap i) := eW.isEmbedding.comp
    (nielsenActualCapDisc_isClosedEmbedding hD hNE hFG hfin w hwD hwN J hc hv (index i)).isEmbedding
  have hAdis : Pairwise (fun f k : A => Disjoint (range (capA f)) (range (capA k))) := by
    simpa only [capA, nielsenActualCapDisc_range] using
      nielsenCappedClosedCap_pairwise_disjoint hD hNE hFG hfin w hwD hwN J hc hv
  have hcapDis : Pairwise (fun i j => Disjoint (range (cap i)) (range (cap j))) := by
    intro i j hij
    change Disjoint (range (eW ∘ capA (index i))) (range (eW ∘ capA (index j)))
    rw [range_comp, range_comp]
    exact Set.disjoint_image_of_injective eW.injective (hAdis (fun he => hij (index.injective he)))
  obtain ⟨hMatch, hMatchCap⟩ := Surfaces.threeSphericalDiscs_proved cap Surfaces.pantsStandardSphereCap
    hcap (fun i => (Surfaces.pantsStandardSphereCap_isClosedEmbedding i).isEmbedding)
    hcapDis Surfaces.pantsStandardSphereCap_pairwise_disjoint
  obtain ⟨F, hF, _hmiss, hFcore, hFopen, _hfront⟩ :=
    exists_nielsen_whole_quotient_capped_map hD hNE hFG hfin w hwD hwN J hc hv S hr
  let G : C(Surfaces.MobiusDomainQuotient P.domain, SphericalDiscSphere) :=
    ⟨fun q => hMatch (eW (F q)), hMatch.continuous.comp (eW.continuous.comp F.continuous)⟩
  have hGemb : Topology.IsEmbedding G := hMatch.isEmbedding.comp (eW.isEmbedding.comp hF)
  have hcapUnion : eW '' (⋃ f : A, range (capA f)) = ⋃ i : Fin 3, range (cap i) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨f, z, hz⟩ := mem_iUnion.mp hx
      obtain ⟨i, rfl⟩ := index.surjective f
      exact mem_iUnion.mpr ⟨i, z, congrArg eW hz⟩
    · intro hy
      obtain ⟨i, z, hz⟩ := mem_iUnion.mp hy
      exact ⟨capA (index i) z, mem_iUnion.mpr ⟨index i, z, rfl⟩, hz⟩
  have hMatchUnion : hMatch '' (⋃ i : Fin 3, range (cap i)) =
      ⋃ i : Fin 3, range (Surfaces.pantsStandardSphereCap i) := by
    simp only [image_iUnion, hMatchCap]
  have hFimage : F '' threeBoundaryOpenCore P hNE = range Eopen := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, (hFopen ⟨q, hq⟩).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.val, q.property, hFopen q⟩
  have hGopen : G '' threeBoundaryOpenCore P hNE =
      (⋃ i : Fin 3, range (Surfaces.pantsStandardSphereCap i))ᶜ := by
    calc
      _ = hMatch '' (eW '' (F '' threeBoundaryOpenCore P hNE)) := by
        rw [image_image, image_image]
        rfl
      _ = _ := by
        rw [hFimage, nielsenOpenCoreCappedEmbedding_range hD hNE hFG hfin w hwD hwN J hc hv S hr,
          eW.image_compl, hcapUnion, hMatch.image_compl, hMatchUnion]
  have hGclosed : G '' threeBoundaryClosedCore P hNE =
      standardPantsSphereMap '' Surfaces.pantsClosedPlanarRegion := by
    have hcl : IsClosed (G '' closure (threeBoundaryOpenCore P hNE)) := by
      rw [closure_threeBoundaryOpenCore]
      exact (hcompact.image G.continuous).isClosed
    rw [← closure_threeBoundaryOpenCore,
      compact_image_closure_eq G G.continuous _ hcl, hGopen, standardPantsSphereMap_closed_image]
  let K : threeBoundaryClosedCore P hNE ≃ₜ
      ↥(standardPantsSphereMap '' Surfaces.pantsClosedPlanarRegion) :=
    (hGemb.homeomorphImage (threeBoundaryClosedCore P hNE)).trans (Homeomorph.setCongr hGclosed)
  let e := K.trans (standardPantsSphereMap_isEmbedding.homeomorphImage Surfaces.pantsClosedPlanarRegion).symm
  have he (q : threeBoundaryClosedCore P hNE) : standardPantsSphereMap (e q).val = G q.val :=
    congrArg Subtype.val
      ((standardPantsSphereMap_isEmbedding.homeomorphImage Surfaces.pantsClosedPlanarRegion).apply_symm_apply (K q))
  let G' : C(Surfaces.MobiusDomainQuotient P.domain, Mobius.ExtendedComplex) :=
    (ContinuousMap.ofClass Surfaces.pantsComplexSphereHomeomorph.symm).comp G
  have hG' : Topology.IsEmbedding G' :=
    Surfaces.pantsComplexSphereHomeomorph.symm.isEmbedding.comp hGemb
  refine ⟨e, G', hG', ?_, fun i q => ?_⟩
  · intro q
    change Surfaces.pantsComplexSphereHomeomorph.symm (G q.val) = _
    rw [← he q]
    exact Surfaces.pantsComplexSphereHomeomorph.symm_apply_apply _
  have hsource : eW (Ecore q) ∈ range (cap i) ↔ q.val ∈ C i := by
    change eW (Ecore q) ∈ range (eW ∘ capA (index i)) ↔ _
    rw [range_comp, eW.injective.mem_set_image,
      nielsenWholeCoreCappedEmbedding_mem_cap_iff hD hNE hFG hfin w hwD hwN J hc hv S hr]
    rw [← hindexFun i]
    rfl
  have hmove : G q.val ∈ range (Surfaces.pantsStandardSphereCap i) ↔ eW (Ecore q) ∈ range (cap i) := by
    change hMatch (eW (F q.val)) ∈ _ ↔ _
    rw [hFcore q, ← hMatchCap i, hMatch.injective.mem_set_image]
  calc
    q.val ∈ C i ↔ eW (Ecore q) ∈ range (cap i) := hsource.symm
    _ ↔ G q.val ∈ range (Surfaces.pantsStandardSphereCap i) := hmove.symm
    _ ↔ standardPantsSphereMap (e q).val ∈ range (Surfaces.pantsStandardSphereCap i) := by rw [he]
    _ ↔ (e q).val ∈ Surfaces.pantsModelBoundaryCircle i :=
      standardPantsSphereMap_mem_cap_iff _ (e q).property i

/-- The original whole compact core comparison, with every original
boundary label retained. Its ambient embedding is supplied by the
stronger construction above. -/
theorem threeBoundaryClosedCore_exists_labelled_homeomorph
    {H : Subgroup Mobius.complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
    {hNE : DiscreteGroups.IsNonElementary H} {hFG : H.FG}
    (h : HasNielsenFuchsianSignature P hNE hFG 0 [] 0 3)
    (C : Fin 3 → Set (Surfaces.MobiusDomainQuotient P.domain))
    (hC : Function.Injective C)
    (hcensus : range C = {T | ∃ x ∈ frontier (threeBoundaryOpenCore P hNE),
      connectedComponentIn (frontier (threeBoundaryOpenCore P hNE)) x = T}) :
    ∃ e : threeBoundaryClosedCore P hNE ≃ₜ Surfaces.pantsClosedPlanarRegion,
      ∀ (i : Fin 3) (q : threeBoundaryClosedCore P hNE),
        q.val ∈ C i ↔ (e q).val ∈ Surfaces.pantsModelBoundaryCircle i := by
  obtain ⟨e, _G, _hG, _hpoint, he⟩ :=
    threeBoundaryClosedCore_exists_labelled_ambient_embedding h C hC hcensus
  exact ⟨e, he⟩

end LowDimensionalTopology.Geometry.Fuchsian
