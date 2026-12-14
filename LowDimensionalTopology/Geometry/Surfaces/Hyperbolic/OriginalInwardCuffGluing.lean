/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnalyticCuffGluing
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalInwardCuffFrames

/-! Actual cuff gluing selected from the entire intrinsic kernel inward
side. The constructed analytic collar map sends source interior to the
actual target exterior; this is proved, not an assumed compatibility field. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius TauCeti.UpperHalfPlane Matrix.SpecialLinearGroup

/-- A side-reversing full-period lift sends the actual source interior
outside the actual target closure, using the chosen inward frames. -/
theorem inward_cuff_lift_interior_outside
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (K : Set X) (U : Set Y) (B C : PSL(2, ℝ))
    (hB : ∀ z ∈ M.halfPlaneCover ⁻¹' K, 0 < (B • z : ℍ).re)
    (hC : ∀ z ∈ N.halfPlaneCover ⁻¹' U, 0 < (C • z : ℍ).re)
    (t : ℝ) (z : ℍ) (hz : M.halfPlaneCover z ∈ K) :
    N.halfPlaneCover ((C⁻¹ * cyclicBoundaryLift t * B) • z) ∉ closure U := by
  intro hcl
  have hclosed : closure (N.halfPlaneCover ⁻¹' U) ⊆ {w : ℍ | 0 ≤ (C • w : ℍ).re} :=
    closure_minimal (fun w hw => (hC w hw).le)
      (isClosed_le continuous_const (UpperHalfPlane.continuous_re.comp (continuous_const_smul C)))
  have hw : (C⁻¹ * cyclicBoundaryLift t * B) • z ∈ closure (N.halfPlaneCover ⁻¹' U) := by
    rw [← N.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      N.halfPlaneCover_covering.continuous]
    exact hcl
  have hnonneg := hclosed hw
  change 0 ≤ (C • (C⁻¹ * cyclicBoundaryLift t * B) • z : ℍ).re at hnonneg
  simp only [mul_smul, smul_inv_smul] at hnonneg
  have hneg := (cyclicBoundaryLift_negative_iff t (B • z)).mpr (hB z hz)
  exact (not_lt_of_ge hnonneg) hneg

private theorem inward_cyclic_collar_embedding_analytic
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
exact full-period arclength clocks `u ↦ t - u`. Both entire actual lifted kernels select the frames. The actual source
interior is sent outside the actual target closed kernel. -/
theorem OriginalClosedGeodesic.exists_inward_analytic_collar_gluing
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (K : Set X) (U : Set Y) (hK : IsOpen K) (hU : IsOpen U)
    (hKconn : IsPreconnected (M.halfPlaneCover ⁻¹' K))
    (hUconn : IsPreconnected (N.halfPlaneCover ⁻¹' U))
    (hqfront : range q.curve ⊆ frontier K) (hrfront : range r.curve ⊆ frontier U)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (hlen : q.length = r.length) :
    ∃ (B C : PSL(2, ℝ))
      (hB : ∀ u : ℝ, M.halfPlaneCover (B⁻¹ • geodesicLine 1 u) ∈
        q.tubularNeighborhood (collarHalfWidth q.length.toReal)),
      (∀ z ∈ M.halfPlaneCover ⁻¹' K, 0 < (B • z : ℍ).re) ∧
      (∀ z ∈ N.halfPlaneCover ⁻¹' U, 0 < (C • z : ℍ).re) ∧
      ∀ t : ℝ, ∃ G : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
          r.tubularNeighborhood (collarHalfWidth r.length.toReal),
        RiemannAnalyticMap q.collarAtlas r.collarAtlas G ∧
        G '' {x | x.val ∈ range q.curve} = {y | y.val ∈ range r.curve} ∧
        (∀ x, x.val ∈ K → (G x).val ∉ closure U) ∧
        (∀ y, y.val ∈ U → (G.symm y).val ∉ closure K) ∧
        ∀ u : ℝ, (G ⟨M.halfPlaneCover (B⁻¹ • geodesicLine 1 u), hB u⟩).val =
          N.halfPlaneCover (C⁻¹ • geodesicLine 1 (t - u)) := by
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
  refine ⟨B, C, hBmem, hBin, hCin, fun t => ?_⟩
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
      (hFa.comp (inward_cyclic_collar_embedding_analytic q f qc Eq hEq))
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
  refine ⟨G, hGa, hGtrace, hGside, hGsideInv, fun u => ?_⟩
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

/-- Any two actual intrinsic pants cuffs of equal full length admit the
same inward-compatible analytic collar gluing and inverse. The entire
lifted kernel connectedness is derived from the original extensions;
the caller supplies no side or connectedness certificate. -/
theorem intrinsic_pants_cuffs_exists_inward_analytic_gluing
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (P : Set X) (U : Set Y) (hP : IsHyperbolicPairOfPants M P) (hU : IsHyperbolicPairOfPants N U)
    (s : M.discCover ⁻¹' P) (v : N.discCover ⁻¹' U)
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P s))
    (r : OriginalClosedGeodesic (pantsNielsenExtensionModel N U v))
    (hqfront : range q.curve ⊆ frontier (pantsNielsenKernel M P s))
    (hrfront : range r.curve ⊆ frontier (pantsNielsenKernel N U v))
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P s))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension N U v))
    (hlen : q.length = r.length) :
    ∃ (B C : PSL(2, ℝ))
      (hB : ∀ u : ℝ, (pantsNielsenExtensionModel M P s).halfPlaneCover (B⁻¹ • geodesicLine 1 u) ∈
        q.tubularNeighborhood (collarHalfWidth q.length.toReal)),
      ∀ t : ℝ, ∃ G : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
          r.tubularNeighborhood (collarHalfWidth r.length.toReal),
        RiemannAnalyticMap q.collarAtlas r.collarAtlas G ∧
        G '' {x | x.val ∈ range q.curve} = {y | y.val ∈ range r.curve} ∧
        (∀ x, x.val ∈ pantsNielsenKernel M P s → (G x).val ∉ closure (pantsNielsenKernel N U v)) ∧
        (∀ y, y.val ∈ pantsNielsenKernel N U v → (G.symm y).val ∉ closure (pantsNielsenKernel M P s)) ∧
        ∀ u : ℝ, (G ⟨(pantsNielsenExtensionModel M P s).halfPlaneCover
            (B⁻¹ • geodesicLine 1 u), hB u⟩).val =
          (pantsNielsenExtensionModel N U v).halfPlaneCover (C⁻¹ • geodesicLine 1 (t - u)) := by
  obtain ⟨B, C, hB, _hBin, _hCin, hG⟩ :=
    q.exists_inward_analytic_collar_gluing r (pantsNielsenKernel M P s) (pantsNielsenKernel N U v)
      (isOpen_openLiftKernel M P s hP.1) (isOpen_openLiftKernel N U v hU.1)
      (pantsOriginalKernel_halfPlane_preimage_preconnected M P s)
      (pantsOriginalKernel_halfPlane_preimage_preconnected N U v)
      hqfront hrfront hq hr hlen
  exact ⟨B, C, hB, hG⟩

end LowDimensionalTopology.Geometry.Surfaces
