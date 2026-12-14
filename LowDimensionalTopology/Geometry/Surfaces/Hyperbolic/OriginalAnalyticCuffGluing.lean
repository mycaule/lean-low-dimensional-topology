/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCyclicBoundaryCollars
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCollars
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLifting

/-!
# Actual analytic collar maps for arbitrary original simple cuffs

Equal full cuff lengths supply a genuine analytic homeomorphism between
their actual open intrinsic collars for every real arclength shift. The
construction passes through their actual full-period cyclic cylinders,
then uses analytic local inverses of the original covering projections.
No ambient surface or pants quotient is assembled here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius TauCeti.UpperHalfPlane Matrix.SpecialLinearGroup

/-- The original complex atlas on the actual canonical-width cuff collar. -/
def OriginalClosedGeodesic.collarAtlas
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M) :
    RiemannAtlas (q.tubularNeighborhood (collarHalfWidth q.length.toReal)) :=
  R.toRiemannAtlas.liftLocalHomeomorph Subtype.val
    (q.isOpen_tubularNeighborhood _
      (collarHalfWidth_pos q.length_toReal_pos)).isOpenEmbedding_subtypeVal.isLocalHomeomorph

/-- Regard the entire actual cuff trace as the corresponding subspace of
its actual open collar. -/
def OriginalClosedGeodesic.collarTraceHomeomorph
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M) :
    range q.curve ≃ₜ
      {x : q.tubularNeighborhood (collarHalfWidth q.length.toReal) | x.val ∈ range q.curve} where
  toFun x := ⟨⟨x.val, q.trace_subset_tubularNeighborhood _
    (collarHalfWidth_pos q.length_toReal_pos) x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- A cuff-preserving actual collar homeomorphism supplies an actual
homeomorphism of the two full boundary traces, suitable for finite pants
quotients, including self gluing of two differently labelled cuffs. -/
def OriginalClosedGeodesic.boundaryHomeomorphOfCollar
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (G : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
      r.tubularNeighborhood (collarHalfWidth r.length.toReal))
    (htrace : G '' {x | x.val ∈ range q.curve} = {y | y.val ∈ range r.curve}) :
    range q.curve ≃ₜ range r.curve :=
  q.collarTraceHomeomorph.trans
    ((G.image {x | x.val ∈ range q.curve}).trans
      ((Homeomorph.setCongr htrace).trans r.collarTraceHomeomorph.symm))

theorem OriginalClosedGeodesic.boundaryHomeomorphOfCollar_apply
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (G : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
      r.tubularNeighborhood (collarHalfWidth r.length.toReal))
    (htrace : G '' {x | x.val ∈ range q.curve} = {y | y.val ∈ range r.curve})
    (x : range q.curve) :
    (q.boundaryHomeomorphOfCollar r G htrace x).val =
      (G ⟨x.val, q.trace_subset_tubularNeighborhood _
        (collarHalfWidth_pos q.length_toReal_pos) x.property⟩).val := rfl

private theorem cyclic_collar_embedding_analytic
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
exact full-period arclength clocks `u ↦ t - u`. This is a two-sided collar
comparison; selecting the inward side of a particular pants kernel is a
separate labelled-boundary assertion. -/
theorem OriginalClosedGeodesic.exists_analytic_collar_gluing
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (hlen : q.length = r.length) :
    ∃ (B C : PSL(2, ℝ))
      (hB : ∀ u : ℝ, M.halfPlaneCover (B⁻¹ • geodesicLine 1 u) ∈
        q.tubularNeighborhood (collarHalfWidth q.length.toReal)),
      ∀ t : ℝ, ∃ G : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
          r.tubularNeighborhood (collarHalfWidth r.length.toReal),
        RiemannAnalyticMap q.collarAtlas r.collarAtlas G ∧
        G '' {x | x.val ∈ range q.curve} = {y | y.val ∈ range r.curve} ∧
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
  obtain ⟨B, hBaxis, hBfiber⟩ :=
    q.cyclic_normalized_axis_fibers_of_covers hp A hAΓ hA ht hcov f rfl
  obtain ⟨C, hCaxis, hCfiber⟩ :=
    r.cyclic_normalized_axis_fibers_of_covers hrp D hDΔ hD hDt hrcov g rfl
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
  refine ⟨B, C, hBmem, fun t => ?_⟩
  have hC' (z w : ℍ) : NR.halfPlaneCover z = NR.halfPlaneCover w ↔
      ∃ n : ℤ, C • w = ((dilation (n * q.length.toReal) : SL(2, ℝ)) : PSL(2, ℝ)) • C • z := by
    simpa only [hlen] using hCfiber z w
  obtain ⟨F, hFa, _hsquare, _hdist, hclock⟩ :=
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
      (hFa.comp (cyclic_collar_embedding_analytic q f qc Eq hEq))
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
    have hEre : (Er (G x)).val = F (Eq x).val := by
      change (Er (Er.symm (T (Eq x)))).val = _
      rw [Er.apply_symm_apply]
      rfl
    rw [← hEqiff, ← hEriff, hEre, ← hFtrace, F.injective.mem_set_image]
  refine ⟨G, hGa, hGtrace, fun u => ?_⟩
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
