/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullTurnCuffClass
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSelfMarkingShift

/-! The actual full angular turn supplies the original ordered marked
pants transport. Its completed source corrections project to the actual
ambient turn, including at every closed-kernel boundary point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian
open AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
private theorem fullTurn_exists_completed_piece
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (C : X ≃ₜ X)
    (hCcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q
          (elementaryMap (canonicalBandWidth s hs) (-(2 * s)) z))
    (hCoff : ∀ x, x ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      closedCanonicalSlopeBand s → C x = x) (a : Fin (2 * g - 2)) :
    ∃ H : closure (D.pants a).kernel ≃ₜ closure (D.pants a).kernel,
      (∀ y, (H y).val ∈ (D.pants a).kernel ↔ y.val ∈ (D.pants a).kernel) ∧
      (∀ y, (D.pants a).projection (H y).val = C ((D.pants a).projection y.val)) ∧
      ∀ i y, (H y).val ∈ range ((D.pants a).cuff i).curve ↔
        y.val ∈ range ((D.pants a).cuff i).curve := by
  let := R.t2Space
  let P := D.pants a
  obtain ⟨S, hproject, haxis, hU, hfamily⟩ :=
    OriginalFNRealization.exists_actual_piece_corrections D j hp A Q s hs hAΓ hcov hQA a
  obtain ⟨side, H, _hside, hcollar, hoff, hopen⟩ := hfamily (2 * s)
  have hkernel (y : closure P.kernel) (hy : y.val ∈ P.kernel) :
      P.projection (H y).val = C (P.projection y.val) := by
    by_cases hsupp : P.projection y.val ∈
        LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s
    · obtain ⟨i, hi, hyU⟩ :=
        OriginalFNRealization.active_collar_covers_angular_support D j hp A Q s hs hAΓ hcov hQA
          a y.val hy hsupp
      rw [← hU i hi] at hyU
      obtain ⟨z, hz, hzy⟩ := hyU
      have hzK : LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z ∈
          closure P.kernel := hzy.symm ▸ y.property
      have he : (⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z, hzK⟩ :
          closure P.kernel) = y := Subtype.ext hzy
      have hh := congrArg P.projection (hcollar i hi ⟨z, hz⟩ hzK)
      rw [he, hproject i hi] at hh
      calc
        P.projection (H y).val = LiZhongQC.adjustProjection M.halfPlaneCover Q
            (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) (2 * s) 0 (side i) z) := hh
        _ = LiZhongQC.adjustProjection M.halfPlaneCover Q
            (elementaryMap (canonicalBandWidth s hs) (-(2 * s)) z) :=
          originalCuff_fullTurn_book_projection (D.cuff j) (D.simple j) hp A Q s hs hAΓ hcov hQA
            0 (side i) z hz
        _ = C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) := (hCcollar z hz).symm
        _ = C (P.projection y.val) := congrArg C ((hproject i hi z).symm.trans (congrArg P.projection hzy))
    · rw [hoff y hsupp, hCoff _ hsupp]
  have hd : DenseRange (inclusion (show P.kernel ⊆ closure P.kernel from subset_closure)) :=
    (denseRange_inclusion_iff _).mpr subset_rfl
  have hall : ∀ y : closure P.kernel, P.projection (H y).val = C (P.projection y.val) := by
    have he := hd.equalizer
      (P.projection.continuous.comp (continuous_subtype_val.comp H.continuous))
      (C.continuous.comp (P.projection.continuous.comp continuous_subtype_val))
      (funext fun y => hkernel ⟨y.val, subset_closure y.property⟩ y.property)
    exact congrFun he
  refine ⟨H, hopen, hall, ?_⟩
  intro i y
  by_cases hi : (inc.copy.symm (a, i)).1 = j
  · exact completed_cuff_correction_mem_iff P i (Q * S i) s hs (haxis i hi)
      (2 * s) 0 (side i) H (hcollar i hi) y
  · have hfix := OriginalFNRealization.completed_correction_fixes_inactive_cuff
      D j hp A Q s hs hAΓ hcov hQA a H hoff i hi
    apply completed_cuff_mem_iff_of_preserving_surjective P H i
    · intro x
      rw [hfix x]
      exact x.property
    · intro x
      exact ⟨x, congrArg Subtype.val (hfix x)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem fullTurn_all_cuffs_freelyHomotopic
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (C : X ≃ₜ X)
    (hCcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q
          (elementaryMap (canonicalBandWidth s hs) (-(2 * s)) z))
    (hCoff : ∀ x, x ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      closedCanonicalSlopeBand s → C x = x) (k : Fin (3 * g - 3)) :
    LiZhongQC.FreelyHomotopic
      ⟨C.symm (D.cuff k).toLoop.1, (D.cuff k).toLoop.2.map C.symm.continuous⟩ (D.cuff k).toLoop := by
  have hforward : LiZhongQC.FreelyHomotopic
      ⟨C (D.cuff k).toLoop.1, (D.cuff k).toLoop.2.map C.continuous⟩ (D.cuff k).toLoop := by
    by_cases hk : k = j
    · subst k
      exact originalCuff_fullTurn_freelyHomotopic (D.cuff j) (D.simple j) hp A Q s hs hAΓ hcov hQA
        C hCcollar
    · have hdis : Disjoint (range (D.cuff j).curve) (range (D.cuff k).curve) :=
        D.decomposing.pairwise_disjoint (mem_range_self j) (mem_range_self k)
          (fun h => hk (D.distinct h).symm)
      have hc := originalCuff_compact_support_disjoint_other_cuff (D.cuff j) (D.cuff k)
        (D.simple j) (D.simple k) hdis hp A Q s hs hAΓ hcov hQA
      apply LiZhongQC.s30b_fh_of_eq
      intro t
      exact hCoff _ (fun h => disjoint_left.mp hc h (mem_range_self (t : ℝ)))
  have hback := LiZhongQC.s30b_fh_map C.symm.continuous hforward
  have he : LiZhongQC.FreelyHomotopic (D.cuff k).toLoop
      ⟨C.symm (C (D.cuff k).toLoop.1),
        ((D.cuff k).toLoop.2.map C.continuous).map C.symm.continuous⟩ :=
    LiZhongQC.s30b_fh_of_eq fun t => (C.symm_apply_apply ((D.cuff k).toLoop.2 t)).symm
  exact LiZhongQC.s30b_fh_symm (LiZhongQC.s30b_fh_trans he hback)

set_option backward.isDefEq.respectTransparency false in
/-- The actual full angular collar map and any positive smooth marking
homotopic to its inverse carry the entire unchanged ordered original pants
realization, including all intrinsic closed cuff labels. -/
theorem originalFNMarkedTransport_of_fullTurn
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D₀ : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D₀.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (C : X ≃ₜ X)
    (hCcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q
          (elementaryMap (canonicalBandWidth s hs) (-(2 * s)) z))
    (hCoff : ∀ x, x ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      closedCanonicalSlopeBand s → C x = x)
    (f : SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
    (hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph)
    (hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass f.toHomeomorph)
      (ContinuousMap.ofClass C.symm)) :
    Nonempty (OriginalFNMarkedTransport D₀ (originalFNSelfMarkedSurface R f hf) D₀) := by
  classical
  choose H hopen hproject hlabel using
    fullTurn_exists_completed_piece D₀ j hp A Q s hs hAΓ hcov hQA C hCcollar hCoff
  have hback (a : Fin (2 * g - 2)) (y : closure (D₀.pants a).kernel) :
      (D₀.pants a).projection ((H a).symm y).val =
        C.symm ((D₀.pants a).projection y.val) := by
    have hh := hproject a ((H a).symm y)
    rw [(H a).apply_symm_apply] at hh
    exact ((C.symm_apply_eq).mpr hh).symm
  refine ⟨{
    map := C.symm
    marking_homotopy := hhom.symm
    cuff_orientation := ?_
    component_image := ?_
    closureMap := fun a => (H a).symm
    closure_projection := hback
    closure_cuff := ?_ }⟩
  · intro k
    exact LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_of_homotopic hhom (D₀.cuff k).toLoop)
      (fullTurn_all_cuffs_freelyHomotopic D₀ j hp A Q s hs hAΓ hcov hQA C hCcollar hCoff k)
  · intro a
    change C.symm '' (D₀.component a).val = (D₀.component a).val
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [← (D₀.pants a).projection_kernel_image] at hv ⊢
      obtain ⟨y, hy, rfl⟩ := hv
      let y' : closure (D₀.pants a).kernel := ⟨y, subset_closure hy⟩
      refine ⟨((H a).symm y').val, ?_, hback a y'⟩
      have hh := hopen a ((H a).symm y')
      rw [(H a).apply_symm_apply] at hh
      exact hh.mp hy
    · intro hx
      rw [← (D₀.pants a).projection_kernel_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      let y' : closure (D₀.pants a).kernel := ⟨y, subset_closure hy⟩
      refine ⟨C ((D₀.pants a).projection y), ?_, C.symm_apply_apply _⟩
      have hm : (D₀.pants a).projection (H a y').val ∈ (D₀.component a).val :=
        Eq.mp (congrArg (fun T : Set X => (D₀.pants a).projection (H a y').val ∈ T)
          (D₀.pants a).projection_kernel_image)
          (mem_image_of_mem (D₀.pants a).projection ((hopen a y').mpr hy))
      exact hproject a y' ▸ hm
  · intro a i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hh := hlabel a i ((H a).symm x)
      rw [(H a).apply_symm_apply] at hh
      exact hh.mp hx
    · intro hy
      exact ⟨H a y, (hlabel a i y).mpr hy, (H a).symm_apply_apply y⟩

end LowDimensionalTopology.Geometry.Teichmuller
