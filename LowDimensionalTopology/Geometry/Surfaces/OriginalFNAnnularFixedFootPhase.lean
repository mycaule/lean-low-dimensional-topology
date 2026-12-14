module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNGivenAnnularClock
public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNSinglePointSeamClock
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicCopyPoints

/-! A reflection-fixed actual annular boundary point is a half-period
from the literal original FN selected seam foot of its incident copy.
Arbitrary seed choices and self-glued global cuff images are allowed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian Mobius

structure OriginalFNAnnularClockComparison
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (z : M.discCover ⁻¹' C)
    (T : OriginalPantsAnnularClockLift M C z) where
  map : D.Extension ≃ₜ MobiusDomainQuotient
    ((annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData).domain
  analytic : RiemannAnalyticMap D.riemannSurface.toRiemannAtlas
    (threeBoundaryQuotientRiemannSurface
      (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData).toRiemannAtlas map
  kernel : map '' D.kernel = threeBoundaryOpenCore
    (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData
    (annularPairReflectionDiscGroup_nonElementary T.E T.r T.x T.hE T.hr T.hin)
  projection : ∀ x, T.project (map x) = D.projection x

theorem OriginalFNIntrinsicPants.nonempty_given_annular_clock_comparison
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (z : M.discCover ⁻¹' C)
    (T : OriginalPantsAnnularClockLift M C z) : Nonempty (OriginalFNAnnularClockComparison D z T) := by
  obtain ⟨f, hf, hK, hp⟩ := D.exists_given_annular_clock_comparison z T
  exact ⟨⟨f, hf, hK, hp⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- An arbitrary given reflection-fixed annular foot has half-period
phase relative to a given actual shortest intrinsic seam on the same cuff. -/
theorem OriginalFNIntrinsicPants.phase_sq_of_given_annular_fixed_foot
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (z : M.discCover ⁻¹' C)
    (T : OriginalPantsAnnularClockLift M C z) (F : OriginalFNAnnularClockComparison D z T)
    (i j : Fin 3) (hij : i ≠ j) (p : RiemannSurfaceRectifiableCurvePiece D.riemannSurface)
    (hp₀ : p.curve 0 ∈ range (D.cuff i).curve) (hp₁ : p.curve 1 ∈ range (D.cuff j).curve)
    (hmin : ∀ r : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range r.curve ⊆ closure D.kernel → r.curve 0 ∈ range (D.cuff i).curve →
      r.curve 1 ∈ range (D.cuff j).curve →
        D.model.rectifiableCurveLength p ≤ D.model.rectifiableCurveLength r)
    (b : range (D.cuff i).curve)
    (hfix : annularPairDiscQuotientReflection T.E T.r T.x T.hE T.hr T.hin T.hout (F.map b.val) =
      F.map b.val) :
    originalCuffTwistPhase (D.cuff i) (D.simple i) ⟨p.curve 0, hp₀⟩ b ^ 2 = 1 := by
  let G := (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData
  let U := threeBoundaryOpenCore G
    (annularPairReflectionDiscGroup_nonElementary T.E T.r T.x T.hE T.hr T.hin)
  obtain ⟨A, hcover⟩ := D.model.exists_analyticHomeomorph_realSL T.model F.map F.analytic
  obtain ⟨q, hqpoint, _hprefix, _hlen⟩ := D.model.exists_image_original_closed_geodesic
    T.model F.map (hSLIsometry A) hcover (D.cuff i)
  have hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient G.domain) := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro s t hst
    apply D.simple i
    change (D.cuff i).curve s = (D.cuff i).curve t
    apply F.map.injective
    rw [← hqpoint, ← hqpoint]
    exact hst
  have hqtrace : range q.curve = F.map '' range (D.cuff i).curve := by
    rw [← range_comp]
    exact congrArg range (funext hqpoint)
  have hcomp (k : Fin 3) : ∃ u ∈ frontier U,
      connectedComponentIn (frontier U) u = F.map '' range (D.cuff k).curve := by
    have hk : range (D.cuff k).curve ∈
        {V | ∃ x ∈ frontier D.kernel, connectedComponentIn (frontier D.kernel) x = V} :=
      D.frontier_census ▸ mem_range_self k
    have hh := mem_image_of_mem (fun V : Set D.Extension => F.map '' V) hk
    rw [frontier_component_census_image, F.kernel] at hh
    exact hh
  have hqcomp : ∃ u ∈ frontier U, connectedComponentIn (frontier U) u = range q.curve := by
    rw [hqtrace]
    exact hcomp i
  have hneq : range q.curve ≠ F.map '' range (D.cuff j).curve := by
    intro he
    exact (D.distinct.ne hij) (Set.image_injective.mpr F.map.injective (hqtrace.symm.trans he))
  obtain ⟨p', hp, _hplen, hpmin⟩ := D.model.exists_analyticHomeomorph_shortest_image
    T.model F.map F.analytic D.kernel (range (D.cuff i).curve) (range (D.cuff j).curve) p hmin
  have hp₀' : p'.curve 0 ∈ range q.curve := by
    rw [hp, hqtrace]
    exact mem_image_of_mem F.map hp₀
  have hp₁' : p'.curve 1 ∈ F.map '' range (D.cuff j).curve := by
    rw [hp]
    exact mem_image_of_mem F.map hp₁
  rw [F.kernel, ← hqtrace] at hpmin
  have hfixp := (annularOriginal_shortest_seam_endpoints_fixed T.E T.r T.x T.hE T.hr T.hin T.hout
    (range q.curve) (F.map '' range (D.cuff j).curve) hqcomp (hcomp j) hneq p' hp₀' hp₁' hpmin).1
  let b' : range q.curve := ⟨F.map b.val, hqtrace.symm ▸ mem_image_of_mem F.map b.property⟩
  have hphase := annularOriginalCuff_fixed_feet_phase_sq_eq_one T.E T.r T.x T.hE T.hr T.hin T.hout
    q hq hqcomp ⟨p'.curve 0, hp₀'⟩ b' hfixp hfix
  have htransport := (originalCuffTwistPhase_of_covering_isometry (D.cuff i) q (D.simple i) hq
    F.map (hSLIsometry A) hcover hqpoint).2 ⟨p.curve 0, hp₀⟩ b
  have hpfoot : originalCuffMappedFoot (D.cuff i) q F.map hqpoint ⟨p.curve 0, hp₀⟩ =
      ⟨p'.curve 0, hp₀'⟩ := Subtype.ext (hp 0).symm
  have hbfoot : originalCuffMappedFoot (D.cuff i) q F.map hqpoint b = b' := Subtype.ext rfl
  rw [hpfoot, hbfoot] at htransport
  rwa [htransport] at hphase

/-- Project any intrinsic half-phase at a specified copy to the exact
original global cuff, including either copy of a self-glued boundary. -/
theorem OriginalFNRealization.foot_phase_sq_of_intrinsic_half_phase
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (s : Fin (3 * g - 3) × Fin 2)
    (b : range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve)
    (c : range (D.cuff s.1).curve) (hc : c.val = (D.pants (inc.copy s).1).projection b.val)
    (hhalf : originalCuffTwistPhase ((D.pants (inc.copy s).1).cuff (inc.copy s).2)
      ((D.pants (inc.copy s).1).simple (inc.copy s).2)
      ⟨(D.seam s).curve 0, D.seam_start s⟩ b ^ 2 = 1) :
    originalCuffTwistPhase (D.cuff s.1) (D.simple s.1) (D.foot s) c ^ 2 = 1 := by
  have hq := D.simple (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)).1
  have h := ((D.pants (inc.copy s).1).cuffMap_phase_sq_eq_one_iff (inc.copy s).2 hq _ _).mp hhalf
  have hs : (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)).1 = s.1 :=
    congrArg Prod.fst (inc.copy.symm_apply_apply s)
  let a := (D.pants (inc.copy s).1).cuffMap (inc.copy s).2
    ⟨(D.seam s).curve 0, D.seam_start s⟩
  let d := (D.pants (inc.copy s).1).cuffMap (inc.copy s).2 b
  have hcurve (t : ℝ) : (D.cuff s.1).curve t =
      (D.cuff (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)).1).curve t :=
    congrArg (fun j => (D.cuff j).curve t) hs.symm
  have hphase := (originalCuffTwistPhase_of_covering_isometry
    (D.cuff (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)).1) (D.cuff s.1)
    hq (D.simple s.1) id (IsometryEquiv.refl ℍ) (fun _ => rfl) hcurve).2 a d
  have ha : originalCuffMappedFoot _ _ id hcurve a = D.foot s := by
    apply Subtype.ext
    exact (D.pants (inc.copy s).1).cuffMap_val (inc.copy s).2 _
  have hd : originalCuffMappedFoot _ _ id hcurve d = c := by
    apply Subtype.ext
    exact ((D.pants (inc.copy s).1).cuffMap_val (inc.copy s).2 _).trans hc.symm
  rw [ha, hd] at hphase
  rw [hphase]
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Every reflection-fixed boundary point of the given actual annular
comparison projects to an actual original FN half-seam phase. -/
theorem OriginalFNRealization.exists_half_phase_of_given_annular_fixed_point
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (z : M.discCover ⁻¹' (D.component a).val)
    (T : OriginalPantsAnnularClockLift M (D.component a).val z)
    (y : MobiusDomainQuotient
      ((annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData).domain)
    (hy : y ∈ frontier (threeBoundaryOpenCore
      (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData
      (annularPairReflectionDiscGroup_nonElementary T.E T.r T.x T.hE T.hr T.hin)))
    (hfix : annularPairDiscQuotientReflection T.E T.r T.x T.hE T.hr T.hin T.hout y = y) :
    ∃ (s : Fin (3 * g - 3) × Fin 2) (c : range (D.cuff s.1).curve),
      c.val = T.project y ∧ originalCuffTwistPhase (D.cuff s.1) (D.simple s.1) (D.foot s) c ^ 2 = 1 := by
  classical
  obtain ⟨F⟩ := (D.pants a).nonempty_given_annular_clock_comparison z T
  have hfront : F.map '' frontier (D.pants a).kernel =
      frontier (threeBoundaryOpenCore
        (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData
        (annularPairReflectionDiscGroup_nonElementary T.E T.r T.x T.hE T.hr T.hin)) := by
    rw [F.map.image_frontier, F.kernel]
  obtain ⟨x, hx, hxy⟩ := hfront.symm ▸ hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((D.pants a).frontier_eq_iUnion_cuff.le hx)
  generalize hs : inc.copy.symm (a, i) = s
  have hlabel : inc.copy s = (a, i) := by rw [← hs, inc.copy.apply_symm_apply]
  have ha : (inc.copy s).1 = a := congrArg Prod.fst hlabel
  have hi' : (inc.copy s).2 = i := congrArg Prod.snd hlabel
  cases ha
  cases hi'
  let b : range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve := ⟨x, hi⟩
  have hproj : (D.pants (inc.copy s).1).projection x = T.project y :=
    (F.projection x).symm.trans (congrArg T.project hxy)
  let c : range (D.cuff s.1).curve := by
    refine ⟨T.project y, ?_⟩
    have hc := ((D.pants (inc.copy s).1).cuffMap (inc.copy s).2 b).property
    rw [(D.pants (inc.copy s).1).cuffMap_val (inc.copy s).2 b] at hc
    change (D.pants (inc.copy s).1).projection x ∈ _ at hc
    rw [hproj] at hc
    simpa only [Prod.eta, Equiv.symm_apply_apply] using hc
  have hhalf := (D.pants (inc.copy s).1).phase_sq_of_given_annular_fixed_foot z T F
    (inc.copy s).2 (inc.other s) (inc.other_ne s).symm (D.seam s).toRectifiable
    (D.seam_start s) (D.seam_end s)
    (by intro r hr h₀ h₁; rw [(D.seam s).toRectifiable_length]; exact D.seam_minimal s r hr h₀ h₁)
    b (by
      change annularPairDiscQuotientReflection T.E T.r T.x T.hE T.hr T.hin T.hout (F.map x) = F.map x
      rw [hxy]
      exact hfix)
  exact ⟨s, c, rfl, D.foot_phase_sq_of_intrinsic_half_phase s b c hproj.symm hhalf⟩

end LowDimensionalTopology.Geometry.Teichmuller
