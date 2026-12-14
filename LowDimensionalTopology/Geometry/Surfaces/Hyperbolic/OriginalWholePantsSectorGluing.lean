/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsBoundaryGerms
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsSeamSectorTiling

/-! Actual original whole pants with their actual equal full-period cuffs
supply the same inward analytic collar map, inverse, and native two-sector
seam tiling. Regularity and boundary-line germs are derived internally.
The actual original models and both actual half-plane covers are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius TauCeti.UpperHalfPlane Matrix.SpecialLinearGroup

private theorem whole_pants_cyclic_collar_embedding_analytic
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (f : M.group) (core : OriginalClosedGeodesic (M.cyclicQuotientModel f))
    (E : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
      core.tubularNeighborhood (collarHalfWidth q.length.toReal))
    (hsquare : ∀ x, M.cyclicQuotientProjection f (E x).val = x.val) :
    RiemannAnalyticMap q.collarAtlas (M.cyclicQuotientSurface f).toRiemannAtlas
      (fun x => (E x).val) := by
  apply RiemannAnalyticMap.of_comp_localHomeomorph
    (M.cyclicQuotientProjection_analytic f) (M.cyclicQuotientProjection_isLocalHomeomorph f)
    (continuous_subtype_val.comp E.continuous)
  have he : (M.cyclicQuotientProjection f : _ → X) ∘ (fun x => (E x).val) =
      (Subtype.val : q.tubularNeighborhood (collarHalfWidth q.length.toReal) → X) := funext hsquare
  change RiemannAnalyticMap q.collarAtlas R.toRiemannAtlas
    ((M.cyclicQuotientProjection f : _ → X) ∘ (fun x => (E x).val))
  rw [he]
  exact R.toRiemannAtlas.liftLocalHomeomorph_projection_analytic _ _

/-- Every real shift is realized by an analytic homeomorphism of the
actual original simple-cuff collars. The two original covers give the
exact full-period arclength clocks `u ↦ t - u`. Both entire actual
lifted kernels select the frames. The original covers intertwine the
collar map and its native isometry on neighborhoods of every cuff lift. -/
theorem OriginalClosedGeodesic.exists_whole_pants_sector_gluing
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (K : Set X) (U : Set Y)
    (hKpants : IsHyperbolicPairOfPants M K) (hUpants : IsHyperbolicPairOfPants N U)
    (hKdisc : IsPreconnected (M.discCover ⁻¹' K))
    (hUdisc : IsPreconnected (N.discCover ⁻¹' U))
    (hqfront : range q.curve ⊆ frontier K) (hrfront : range r.curve ⊆ frontier U)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (hlen : q.length = r.length) :
    ∃ (B C : PSL(2, ℝ))
      (hB : ∀ u : ℝ, M.halfPlaneCover (B⁻¹ • geodesicLine 1 u) ∈
        q.tubularNeighborhood (collarHalfWidth q.length.toReal)),
      (∀ z ∈ M.halfPlaneCover ⁻¹' K, 0 < (B • z : ℍ).re) ∧
      (∀ z ∈ N.halfPlaneCover ⁻¹' U, 0 < (C • z : ℍ).re) ∧
      (range q.curve = range (fun u : ℝ =>
        M.halfPlaneCover (B⁻¹ • geodesicLine 1 u))) ∧
      (range r.curve = range (fun u : ℝ =>
        N.halfPlaneCover (C⁻¹ • geodesicLine 1 u))) ∧
      ∀ t : ℝ, ∃ G : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
          r.tubularNeighborhood (collarHalfWidth r.length.toReal),
        RiemannAnalyticMap q.collarAtlas r.collarAtlas G ∧
        G '' {x | x.val ∈ range q.curve} = {y | y.val ∈ range r.curve} ∧
        (∀ x, x.val ∈ K → (G x).val ∉ closure U) ∧
        (∀ y, y.val ∈ U → (G.symm y).val ∉ closure K) ∧
        (∀ x : ℍ, (B • x).re = 0 →
          ∀ᶠ z in 𝓝 x,
            let w := (C⁻¹ * cyclicBoundaryLift t * B) • z
            (M.halfPlaneCover z ∈ K ↔ N.halfPlaneCover w ∉ closure U) ∧
            (M.halfPlaneCover z ∈ closure K ↔ N.halfPlaneCover w ∉ U) ∧
            (M.halfPlaneCover z ∈ closure K ∨ N.halfPlaneCover w ∈ closure U) ∧
            ((M.halfPlaneCover z ∈ closure K ∧ N.halfPlaneCover w ∈ closure U) ↔
              (B • z).re = 0)) ∧
        (∀ x : ℍ, (B • x).re = 0 →
          ∀ᶠ z in 𝓝 x, ∃ hz : M.halfPlaneCover z ∈
            q.tubularNeighborhood (collarHalfWidth q.length.toReal),
            (G ⟨M.halfPlaneCover z, hz⟩).val =
              N.halfPlaneCover ((C⁻¹ * cyclicBoundaryLift t * B) • z)) ∧
        ∀ u : ℝ, (G ⟨M.halfPlaneCover (B⁻¹ • geodesicLine 1 u), hB u⟩).val =
          N.halfPlaneCover (C⁻¹ • geodesicLine 1 (t - u)) := by
  have hK := hKpants.1
  have hU := hUpants.1
  let Edisc : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  have hKconn : IsPreconnected (M.halfPlaneCover ⁻¹' K) := Edisc.isPreconnected_preimage.mpr hKdisc
  have hUconn : IsPreconnected (N.halfPlaneCover ⁻¹' U) := Edisc.isPreconnected_preimage.mpr hUdisc
  obtain ⟨hKreg, hKloc⟩ := hKpants.actual_preimage_regular_line_germs M K hKdisc
  obtain ⟨hUreg, hUloc⟩ := hUpants.actual_preimage_regular_line_germs N U hUdisc
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨Δ, _hΔ, hrp⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, ht, hAΓ, hcov, _hs, hfiber⟩ :=
    q.exists_canonical_collar_fibers_of_circle_injective hp hq
  obtain ⟨D, hD, hDt, hDΔ, hrcov, _hrs, hrfiber⟩ :=
    r.exists_canonical_collar_fibers_of_circle_injective hrp hr
  let f : M.group := ⟨cayleyMobius * realSLMobius A * cayleyMobius⁻¹,
    M.cayley_conjugate_mem_group_of_deck A
      (fun z => LiZhongQC.s30a_p_smul hp hAΓ z)⟩
  let g : N.group := ⟨cayleyMobius * realSLMobius D * cayleyMobius⁻¹,
    N.cayley_conjugate_mem_group_of_deck D
      (fun z => LiZhongQC.s30a_p_smul hrp hDΔ z)⟩
  obtain ⟨B, hBaxis, hBin, hBfiber⟩ :=
    q.inward_cyclic_frame_of_covers K hK hKconn hqfront hp A hAΓ hA ht hcov f rfl
  obtain ⟨C, hCaxis, hCin, hCfiber⟩ :=
    r.inward_cyclic_frame_of_covers U hU hUconn hrfront hrp D hDΔ hD hDt hrcov g rfl
  obtain ⟨qc, hqcov, _hqperiod, _hqinj, hqlen⟩ :=
    q.exists_cyclic_core_of_covers hp A hAΓ hA ht hcov f rfl
  obtain ⟨rc, hrcov', _hrperiod, _hrinj, hrlen⟩ :=
    r.exists_cyclic_core_of_covers hrp D hDΔ hD hDt hrcov g rfl
  let MQ := M.cyclicQuotientModel f
  let NR := N.cyclicQuotientModel g
  obtain ⟨ΓQ, hΓQ, hpQ⟩ := MQ.exists_halfPlaneCover_uniformization
  obtain ⟨ΔR, hΔR, hpR⟩ := NR.exists_halfPlaneCover_uniformization
  have hAQ : A ∈ ΓQ := (hΓQ A).mpr (M.cyclicQuotientModel_halfPlaneCover_deck A f rfl)
  have hDR : D ∈ ΔR := (hΔR D).mpr (N.cyclicQuotientModel_halfPlaneCover_deck D g rfl)
  have hqtrace := qc.trace_eq_normalized_axis_of_covers hpQ A hAQ hA ht hqcov B hBaxis
  have hrtrace := rc.trace_eq_normalized_axis_of_covers hpR D hDR hD hDt hrcov' C hCaxis
  have hqtraceOriginal := q.trace_eq_normalized_axis_of_covers hp A hAΓ hA ht hcov B hBaxis
  have hrtraceOriginal := r.trace_eq_normalized_axis_of_covers hrp D hDΔ hD hDt hrcov C hCaxis
  obtain ⟨Eq, hEq, hEqtrace, _hEqlength⟩ :=
    q.cyclic_tube_homeomorph_of_covers hp A hAΓ hA ht hcov hfiber f rfl qc hqcov hqlen
  obtain ⟨Er, hEr, hErtrace, _hErlength⟩ :=
    r.cyclic_tube_homeomorph_of_covers hrp D hDΔ hD hDt hrcov hrfiber g rfl rc hrcov' hrlen
  have hEqinv (y : qc.tubularNeighborhood (collarHalfWidth q.length.toReal)) :
      (Eq.symm y).val = M.cyclicQuotientProjection f y.val := by
    have hh := hEq (Eq.symm y)
    rw [Eq.apply_symm_apply] at hh
    exact hh.symm
  have hErinv (y : rc.tubularNeighborhood (collarHalfWidth r.length.toReal)) :
      (Er.symm y).val = N.cyclicQuotientProjection g y.val := by
    have hh := hEr (Er.symm y)
    rw [Er.apply_symm_apply] at hh
    exact hh.symm
  have hBmem (u : ℝ) : M.halfPlaneCover (B⁻¹ • geodesicLine 1 u) ∈
      q.tubularNeighborhood (collarHalfWidth q.length.toReal) := by
    apply q.trace_subset_tubularNeighborhood _ (collarHalfWidth_pos q.length_toReal_pos)
    rw [hqtraceOriginal]
    exact mem_range_self u
  refine ⟨B, C, hBmem, hBin, hCin, hqtraceOriginal, hrtraceOriginal, fun t => ?_⟩
  have hC' (z w : ℍ) : NR.halfPlaneCover z = NR.halfPlaneCover w ↔
      ∃ n : ℤ, C • w = ((dilation (n * q.length.toReal) : SL(2, ℝ)) : PSL(2, ℝ)) • C • z := by
    simpa only [hlen] using hCfiber z w
  obtain ⟨F, hFa, hsquare, _hdist, hclock⟩ :=
    exists_analytic_cyclic_boundary_gluing MQ NR B C q.length.toReal hBfiber hC' t
  have hFtrace : F '' range qc.curve = range rc.curve := by
    rw [hqtrace, hrtrace]
    apply subset_antisymm
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      rw [hclock]
      exact mem_range_self _
    · rintro _ ⟨u, rfl⟩
      refine ⟨MQ.halfPlaneCover (B⁻¹ • geodesicLine 1 (t - u)), mem_range_self _, ?_⟩
      rw [hclock, sub_sub_cancel]
  have hFtube : F '' qc.tubularNeighborhood (collarHalfWidth q.length.toReal) =
      rc.tubularNeighborhood (collarHalfWidth r.length.toReal) := by
    simpa only [hlen] using
      qc.tubularNeighborhood_analytic_homeomorph rc F hFa hFtrace (collarHalfWidth q.length.toReal)
  let T := (F.image (qc.tubularNeighborhood (collarHalfWidth q.length.toReal))).trans
    (Homeomorph.setCongr hFtube)
  let G := Eq.trans (T.trans Er.symm)
  have hGsquare (x : q.tubularNeighborhood (collarHalfWidth q.length.toReal)) :
      (G x).val = N.cyclicQuotientProjection g (F (Eq x).val) := by
    exact hErinv (T (Eq x))
  have hEre (x : q.tubularNeighborhood (collarHalfWidth q.length.toReal)) :
      (Er (G x)).val = F (Eq x).val := by
    change (Er (Er.symm (T (Eq x)))).val = _
    rw [Er.apply_symm_apply]
    rfl
  have hGa : RiemannAnalyticMap q.collarAtlas r.collarAtlas G := by
    apply RiemannAnalyticMap.of_comp_localHomeomorph
      (S.toRiemannAtlas.liftLocalHomeomorph_projection_analytic _ _)
      (r.isOpen_tubularNeighborhood _
        (collarHalfWidth_pos r.length_toReal_pos)).isOpenEmbedding_subtypeVal.isLocalHomeomorph
      G.continuous
    have he : (Subtype.val : r.tubularNeighborhood (collarHalfWidth r.length.toReal) → Y) ∘ G =
        (N.cyclicQuotientProjection g : _ → Y) ∘ F ∘ (fun x => (Eq x).val) := funext hGsquare
    rw [he]
    exact (N.cyclicQuotientProjection_analytic g).comp
      (hFa.comp (whole_pants_cyclic_collar_embedding_analytic q f qc Eq hEq))
  have hGtrace : G '' {x | x.val ∈ range q.curve} = {y | y.val ∈ range r.curve} := by
    ext y
    obtain ⟨x, rfl⟩ := G.surjective y
    rw [G.injective.mem_set_image]
    change x.val ∈ range q.curve ↔ (G x).val ∈ range r.curve
    have hEqiff : (Eq x).val ∈ range qc.curve ↔ x.val ∈ range q.curve := by
      change Eq x ∈ {y | y.val ∈ range qc.curve} ↔ _
      rw [← hEqtrace, Eq.injective.mem_set_image]
      rfl
    have hEriff : (Er (G x)).val ∈ range rc.curve ↔ (G x).val ∈ range r.curve := by
      change Er (G x) ∈ {y | y.val ∈ range rc.curve} ↔ _
      rw [← hErtrace, Er.injective.mem_set_image]
      rfl
    rw [← hEqiff, ← hEriff, hEre x, ← hFtrace, F.injective.mem_set_image]
  have hGside (x : q.tubularNeighborhood (collarHalfWidth q.length.toReal))
      (hx : x.val ∈ K) : (G x).val ∉ closure U := by
    obtain ⟨z, hz⟩ := MQ.halfPlaneCover_surjective (Eq x).val
    have hMz : M.halfPlaneCover z = x.val := by
      have hh := hEq x
      rw [← hz] at hh
      exact hh
    rw [hGsquare, ← hz, hsquare]
    exact inward_cuff_lift_interior_outside M N K U B C hBin hCin t z (hMz.symm ▸ hx)
  have hGsideInv (y : r.tubularNeighborhood (collarHalfWidth r.length.toReal))
      (hy : y.val ∈ U) : (G.symm y).val ∉ closure K := by
    obtain ⟨w, hw⟩ := NR.halfPlaneCover_surjective (Er y).val
    let z := (B⁻¹ * cyclicBoundaryLift t * C) • w
    have hNw : N.halfPlaneCover w = y.val := by
      have hh := hEr y
      rw [← hw] at hh
      exact hh
    have hFpoint : F (MQ.halfPlaneCover z) = NR.halfPlaneCover w := by
      rw [hsquare]
      change NR.halfPlaneCover
        ((C⁻¹ * cyclicBoundaryLift t * B) • ((B⁻¹ * cyclicBoundaryLift t * C) • w)) = _
      simp only [mul_smul, smul_inv_smul]
      have hi : cyclicBoundaryLift t • (cyclicBoundaryLift t • (C • w)) = C • w :=
        cyclicBoundaryLift_involutive t (C • w)
      rw [hi, inv_smul_smul]
    have hFy : F (Eq (G.symm y)).val = (Er y).val := by
      have hh := hEre (G.symm y)
      rw [G.apply_symm_apply] at hh
      exact hh.symm
    have hsource : MQ.halfPlaneCover z = (Eq (G.symm y)).val :=
      F.injective (hFpoint.trans (hw.trans hFy.symm))
    have hMz : M.halfPlaneCover z = (G.symm y).val := by
      have hh := hEq (G.symm y)
      rw [← hsource] at hh
      exact hh
    rw [← hMz]
    exact inward_cuff_lift_interior_outside N M U K C B hCin hBin t w (hNw.symm ▸ hy)
  have hLF : (hHyperbolicAxis A hA ht).carrier ⊆ frontier (M.halfPlaneCover ⁻¹' K) := by
    intro z hz
    rw [← M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous]
    apply hqfront
    rw [q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov]
    exact ⟨z, hz, rfl⟩
  have hNF : (hHyperbolicAxis D hD hDt).carrier ⊆ frontier (N.halfPlaneCover ⁻¹' U) := by
    intro z hz
    rw [← N.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      N.halfPlaneCover_covering.continuous]
    apply hrfront
    rw [r.trace_eq_axis_image_of_covers hrp D hDΔ hD hDt hrcov]
    exact ⟨z, hz, rfl⟩
  have hTile (x : ℍ) (hx : (B • x).re = 0) :
      ∀ᶠ z in 𝓝 x,
        let w := (C⁻¹ * cyclicBoundaryLift t * B) • z
        (M.halfPlaneCover z ∈ K ↔ N.halfPlaneCover w ∉ closure U) ∧
        (M.halfPlaneCover z ∈ closure K ↔ N.halfPlaneCover w ∉ U) ∧
        (M.halfPlaneCover z ∈ closure K ∨ N.halfPlaneCover w ∈ closure U) ∧
        ((M.halfPlaneCover z ∈ closure K ∧ N.halfPlaneCover w ∈ closure U) ↔ (B • z).re = 0) := by
    have hxL : x ∈ (hHyperbolicAxis A hA ht).carrier := (Set.ext_iff.mp hBaxis x).mpr hx
    have htile := native_inward_seam_sector_tiling
      (M.halfPlaneCover ⁻¹' K) (N.halfPlaneCover ⁻¹' U)
      (hHyperbolicAxis A hA ht) (hHyperbolicAxis D hD hDt) B C
      (hK.preimage M.halfPlaneCover_covering.continuous)
      (hU.preimage N.halfPlaneCover_covering.continuous) hKreg hUreg hLF hNF hKloc hUloc
      hBaxis hCaxis hBin hCin t x hxL
    dsimp only at htile
    rw [← M.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      M.halfPlaneCover_covering.continuous,
      ← N.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      N.halfPlaneCover_covering.continuous] at htile
    simpa only [mem_preimage, hBaxis, mem_ofPred_eq] using htile
  have hLocalSquare (x : ℍ) (hx : (B • x).re = 0) :
      ∀ᶠ z in 𝓝 x, ∃ hz : M.halfPlaneCover z ∈
        q.tubularNeighborhood (collarHalfWidth q.length.toReal),
        (G ⟨M.halfPlaneCover z, hz⟩).val =
          N.halfPlaneCover ((C⁻¹ * cyclicBoundaryLift t * B) • z) := by
    have hcenter : MQ.halfPlaneCover x ∈
        qc.tubularNeighborhood (collarHalfWidth q.length.toReal) := by
      apply qc.trace_subset_tubularNeighborhood _ (collarHalfWidth_pos q.length_toReal_pos)
      rw [qc.trace_eq_axis_image_of_covers hpQ A hAQ hA ht hqcov]
      exact ⟨x, (Set.ext_iff.mp hBaxis x).mpr hx, rfl⟩
    have hnear : ∀ᶠ z in 𝓝 x, MQ.halfPlaneCover z ∈
        qc.tubularNeighborhood (collarHalfWidth q.length.toReal) :=
      ((qc.isOpen_tubularNeighborhood _ (collarHalfWidth_pos q.length_toReal_pos)).preimage
        MQ.halfPlaneCover_covering.continuous).mem_nhds hcenter
    filter_upwards [hnear] with z hz
    let y : qc.tubularNeighborhood (collarHalfWidth q.length.toReal) :=
      ⟨MQ.halfPlaneCover z, hz⟩
    have hsource : (Eq.symm y).val = M.halfPlaneCover z := hEqinv y
    have hzq : M.halfPlaneCover z ∈
        q.tubularNeighborhood (collarHalfWidth q.length.toReal) :=
      hsource ▸ (Eq.symm y).property
    have hEpoint : Eq ⟨M.halfPlaneCover z, hzq⟩ = y := by
      apply Eq.symm.injective
      rw [Eq.symm_apply_apply]
      exact Subtype.ext hsource.symm
    refine ⟨hzq, ?_⟩
    rw [hGsquare, hEpoint]
    change N.cyclicQuotientProjection g (F (MQ.halfPlaneCover z)) = _
    rw [hsquare]
    rfl
  refine ⟨G, hGa, hGtrace, hGside, hGsideInv, hTile, hLocalSquare, fun u => ?_⟩
  have hcoremem : MQ.halfPlaneCover (B⁻¹ • geodesicLine 1 u) ∈
      qc.tubularNeighborhood (collarHalfWidth q.length.toReal) := by
    apply qc.trace_subset_tubularNeighborhood _ (collarHalfWidth_pos q.length_toReal_pos)
    rw [hqtrace]
    exact mem_range_self u
  let y : qc.tubularNeighborhood (collarHalfWidth q.length.toReal) :=
    ⟨MQ.halfPlaneCover (B⁻¹ • geodesicLine 1 u), hcoremem⟩
  have hEqaxis : Eq ⟨M.halfPlaneCover (B⁻¹ • geodesicLine 1 u), hBmem u⟩ = y := by
    apply Eq.symm.injective
    rw [Eq.symm_apply_apply]
    apply Subtype.ext
    exact (hEqinv y).symm
  rw [hGsquare, hEqaxis]
  change N.cyclicQuotientProjection g (F (MQ.halfPlaneCover (B⁻¹ • geodesicLine 1 u))) = _
  rw [hclock]
  rfl

end LowDimensionalTopology.Geometry.Surfaces
