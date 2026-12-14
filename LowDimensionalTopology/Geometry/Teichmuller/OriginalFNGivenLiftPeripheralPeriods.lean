/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNUniversalDeckWords
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPantsDeckEquiv
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMappedCuffPeriods
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCuffProjectionHomeomorph
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicOrientedPeriod
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices

/-! Produce the target coherent peripheral basis and all three complete
original cuff periods under ONE given whole-disc lift and ONE given
intrinsic quotient square. All supplied matrices and cuff labels remain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic Mobius DiscreteGroups

private theorem given_lift_intertwiner_nontrivial
    (H : ℍ ≃ₜ ℍ) (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (hH : ∀ u, H (A • u) = B • H u) :
    realSLMobius B ≠ 1 := by
  intro hB
  apply hA
  have hact (u : ℍ) : A • u = u := by
    apply H.injective
    rw [hH]
    apply halfPlaneBoundaryPoint_injective
    exact (realSLMobius_action B (H u)).symm.trans (by rw [hB]; rfl)
  simpa only [map_one] using realSLMobius_ext_action A 1 (fun u => by
    simpa only [one_smul] using hact u)

/-- Retaining a common global lift and its actual quotient square retains
the transported free basis and the three full original target periods.
No target peripheral basis, clock or analytic parameter certificate is
input; the target matrix pair is exactly the supplied intertwined pair. -/
theorem original_intrinsic_peripheral_periods_of_given_lift
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    {C : Set X} {Q : Set Y}
    {global : Fin 3 → OriginalClosedGeodesic M} {target : Fin 3 → OriginalClosedGeodesic N}
    (D : OriginalFNIntrinsicPants M C global) (T : OriginalFNIntrinsicPants N Q target)
    (hmodel : T.model = pantsNielsenExtensionModel N Q T.seed)
    (E : X ≃ₜ Y) (Fd : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hFd : ∀ u, N.discCover (Fd u) = E (M.discCover u))
    (hCQ : E '' C = Q) (hseed : T.seed.val = Fd D.seed.val)
    (F : D.Extension ≃ₜ T.Extension)
    (hquot : ∀ u : extendedUnitDisc,
      F (mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) u) =
        mobiusDomainProjection (pantsNielsenExtensionDomain N Q T.seed) (Fd u))
    (hcuff : ∀ i, F '' range (D.cuff i).curve = range (T.cuff i).curve)
    (perm : Equiv.Perm (Fin 3))
    (b : FreeGroupBasis (Fin 2) (pantsNielsenStabilizer M C D.seed))
    (A B : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : ∀ i, discCayleyMobius (A i) = (b i).val)
    (hinter : ∀ i u, Fd (originalSLDiscHomeomorph (A i) u) =
      originalSLDiscHomeomorph (B i) (Fd u))
    (q : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M C D.seed))
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → D.Extension))
    (htrace : ∀ i, range (q i).curve = range (D.cuff (perm i)).curve)
    (ht : ∀ i, 4 < (Matrix.trace (![A 0, A 1, (A 1 * A 0)⁻¹] i).val) ^ 2)
    (hcov : ∀ i, LiZhongQC.Covers (pantsNielsenExtensionModel M C D.seed).halfPlaneCover
      (![A 0, A 1, (A 1 * A 0)⁻¹] i) (q i).toLoop) :
    ∃ bT : FreeGroupBasis (Fin 2) T.model.group,
      (∀ i, discCayleyMobius (B i) = (bT i).val) ∧
      ∃ r : Fin 3 → OriginalClosedGeodesic T.model,
        ∀ i : Fin 3,
          let C := ![B 0, B 1, (B 1 * B 0)⁻¹] i
          range (r i).curve = range (T.cuff (perm i)).curve ∧
          (r i).length = (T.cuff (perm i)).length ∧
          Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → T.Extension) ∧
          (∀ u, T.model.halfPlaneCover (C • u) = T.model.halfPlaneCover u) ∧
          4 < (Matrix.trace C.val) ^ 2 ∧ LiZhongQC.Covers T.model.halfPlaneCover C (r i).toLoop := by
  let C₀ := originalSLDiscCoordinate
  let H : ℍ ≃ₜ ℍ := C₀.trans (Fd.trans C₀.symm)
  have hHC (u : ℍ) : C₀ (H u) = Fd (C₀ u) := C₀.apply_symm_apply _
  have hH (i : Fin 2) (u : ℍ) : H (A i • u) = B i • H u := by
    apply C₀.injective
    rw [hHC, ← originalSLDiscHomeomorph_coordinate, hinter,
      ← hHC, originalSLDiscHomeomorph_coordinate]
  have hglobalSquare (u : ℍ) : N.halfPlaneCover (H u) = E (M.halfPlaneCover u) := by
    change N.discCover (C₀ (H u)) = E (M.discCover (C₀ u))
    rw [hHC, hFd]
  have hsquare (u : ℍ) : T.model.halfPlaneCover (H u) =
      F ((pantsNielsenExtensionModel M C D.seed).halfPlaneCover u) := by
    rw [hmodel]
    change mobiusDomainProjection (pantsNielsenExtensionDomain N Q T.seed) (C₀ (H u)) =
      F (mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) (C₀ u))
    rw [hHC]
    exact (hquot (C₀ u)).symm
  have hmem (x : X) : E x ∈ Q ↔ x ∈ C := by
    rw [← hCQ]
    exact E.injective.mem_set_image
  have hpre : Fd '' (M.discCover ⁻¹' C) = N.discCover ⁻¹' Q := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      change N.discCover (Fd v) ∈ Q
      rw [hFd]
      exact (hmem _).mpr hv
    · intro hu
      refine ⟨Fd.symm u, ?_, Fd.apply_symm_apply u⟩
      apply (hmem _).mp
      rw [← hFd, Fd.apply_symm_apply]
      exact hu
  have hcomp : Fd '' connectedComponentIn (M.discCover ⁻¹' C) D.seed.val =
      connectedComponentIn (N.discCover ⁻¹' Q) T.seed.val := by
    rw [Fd.image_connectedComponentIn D.seed.property, hpre, ← hseed]
  let : MulAction (pantsNielsenStabilizer M C D.seed) extendedUnitDisc :=
    mobiusDomainAction (pantsNielsenExtensionDomain M C D.seed)
  let : MulAction (pantsNielsenStabilizer N Q T.seed) extendedUnitDisc :=
    mobiusDomainAction (pantsNielsenExtensionDomain N Q T.seed)
  obtain ⟨ρ, hρ⟩ := exists_originalFNPantsDeckEquiv M N C Q D.seed T.seed E Fd hFd hcomp
  have hBglobal (i : Fin 2) : ∀ u, N.halfPlaneCover (B i • u) = N.halfPlaneCover u := by
    have hdeckA : ∀ u, M.halfPlaneCover (A i • u) = M.halfPlaneCover u := by
      apply (M.cayley_conjugate_mem_group_iff_deck (A i)).mp
      change discCayleyMobius (A i) ∈ M.group
      rw [hA]
      exact (b i).property.1
    intro u
    obtain ⟨v, rfl⟩ := H.surjective u
    rw [← hH, hglobalSquare, hdeckA, hglobalSquare]
  have hBρ (i : Fin 2) : discCayleyMobius (B i) = (ρ (b i)).val := by
    let Z := unitDiscMobiusInvariantDomain N.group N.invariant
    let : MulAction N.group extendedUnitDisc := mobiusDomainAction Z
    let : IsCancelSMul N.group extendedUnitDisc := mobius_discontinuous_noElliptic_isCancelSMul N.group
      ((isMobiusDiscontinuousOn_iff_subtype N.group extendedUnitDisc N.invariant).mp N.discontinuous)
      N.no_elliptic
    let c : N.group := ⟨(ρ (b i)).val, (ρ (b i)).property.1⟩
    let d : N.group := ⟨discCayleyMobius (B i), N.cayley_conjugate_mem_group_of_deck _ (hBglobal i)⟩
    have hsource (u : extendedUnitDisc) : b i • u = originalSLDiscHomeomorph (A i) u := by
      apply Subtype.ext
      rw [originalSLDiscHomeomorph_coe, hA]
      rfl
    have htarget (u : extendedUnitDisc) : d • u = originalSLDiscHomeomorph (B i) u := by
      apply Subtype.ext
      rw [originalSLDiscHomeomorph_coe]
      rfl
    let u : extendedUnitDisc := discFiniteHomeomorph.symm 0
    have he : c • Fd u = d • Fd u := by
      calc
        c • Fd u = Fd (b i • u) := (hρ (b i) u).symm
        _ = d • Fd u := by rw [hsource, hinter, htarget]
    exact (congrArg (fun a : N.group => a.val) (IsCancelSMul.right_cancel c d (Fd u) he)).symm
  let ρ' : pantsNielsenStabilizer M C D.seed ≃* T.model.group :=
    ρ.trans (MulEquiv.subgroupCongr (by rw [hmodel]; rfl))
  let bT := b.map ρ'
  have hbT (i : Fin 2) : discCayleyMobius (B i) = (bT i).val := hBρ i
  have hHfull (i : Fin 3) (u : ℍ) :
      H ((![A 0, A 1, (A 1 * A 0)⁻¹] i) • u) =
        (![B 0, B 1, (B 1 * B 0)⁻¹] i) • H u := by
    fin_cases i
    · exact hH 0 u
    · exact hH 1 u
    · exact original_SL_intertwiner_inv H (A 1 * A 0) (B 1 * B 0)
        (original_SL_intertwiner_mul H _ _ _ _ (hH 1) (hH 0)) u
  have hperiod (i : Fin 3) : ∃ r : OriginalClosedGeodesic T.model,
      range r.curve = range (T.cuff (perm i)).curve ∧ r.length = (T.cuff (perm i)).length ∧
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → T.Extension) ∧
      (∀ u, T.model.halfPlaneCover ((![B 0, B 1, (B 1 * B 0)⁻¹] i) • u) = T.model.halfPlaneCover u) ∧
      4 < (Matrix.trace (![B 0, B 1, (B 1 * B 0)⁻¹] i).val) ^ 2 ∧
      LiZhongQC.Covers T.model.halfPlaneCover (![B 0, B 1, (B 1 * B 0)⁻¹] i) r.toLoop := by
    let Aᵢ := ![A 0, A 1, (A 1 * A 0)⁻¹] i
    let Bᵢ := ![B 0, B 1, (B 1 * B 0)⁻¹] i
    have hdA : ∀ u, (pantsNielsenExtensionModel M C D.seed).halfPlaneCover (Aᵢ • u) =
        (pantsNielsenExtensionModel M C D.seed).halfPlaneCover u := by
      apply ((pantsNielsenExtensionModel M C D.seed).cayley_conjugate_mem_group_iff_deck Aᵢ).mp
      fin_cases i
      · change discCayleyMobius (A 0) ∈ pantsNielsenStabilizer M C D.seed
        rw [hA]
        exact (b 0).property
      · change discCayleyMobius (A 1) ∈ pantsNielsenStabilizer M C D.seed
        rw [hA]
        exact (b 1).property
      · change originalDiscPeriodHom (A 1 * A 0)⁻¹ ∈ pantsNielsenStabilizer M C D.seed
        rw [map_inv, map_mul]
        change (discCayleyMobius (A 1) * discCayleyMobius (A 0))⁻¹ ∈ _
        rw [hA, hA]
        exact (pantsNielsenStabilizer M C D.seed).inv_mem
          ((pantsNielsenStabilizer M C D.seed).mul_mem (b 1).property (b 0).property)
    have hdB : ∀ u, T.model.halfPlaneCover (Bᵢ • u) = T.model.halfPlaneCover u := by
      intro u
      obtain ⟨v, rfl⟩ := H.surjective u
      rw [← hHfull, hsquare, hdA, hsquare]
    have hnA : realSLMobius Aᵢ ≠ 1 := by
      intro he
      have hs := hSL_trace_sq_of_projection_one Aᵢ he
      have hh := ht i
      linarith
    have hnB := given_lift_intertwiner_nontrivial H Aᵢ Bᵢ hnA (hHfull i)
    have hc := original_cuff_covers_or_reverse_of_actual_intertwiner (q i) (T.cuff (perm i))
      (hq i) (T.simple (perm i)) F (ContinuousMap.ofClass H) hsquare Aᵢ Bᵢ (hHfull i) (hcov i) hdB
      (by rw [htrace]; exact hcuff (perm i))
    let := T.riemannSurface.toRiemannAtlas.toChartedSpace
    obtain ⟨Γ, hΓ, hp⟩ := T.model.exists_halfPlaneCover_uniformization
    have hBΓ : Bᵢ ∈ Γ := (hΓ Bᵢ).mpr hdB
    have htB : 4 < (Matrix.trace Bᵢ.val) ^ 2 := by
      rcases hc with hc | hc
      · exact (T.cuff (perm i)).trace_sq_gt_four_of_actual_covers hp Bᵢ hBΓ hnB hc
      · have hci : LiZhongQC.Covers T.model.halfPlaneCover Bᵢ⁻¹ (T.cuff (perm i)).toLoop := by
          simpa only [Path.symm_symm] using covers_reverse hc
        have hni : realSLMobius Bᵢ⁻¹ ≠ 1 := by rw [map_inv]; exact inv_ne_one.mpr hnB
        have hh := (T.cuff (perm i)).trace_sq_gt_four_of_actual_covers hp Bᵢ⁻¹ (Γ.inv_mem hBΓ) hni hci
        rwa [hSL_trace_inverse] at hh
    obtain ⟨r, hr, hrcov, hrtrace, hrlen⟩ :=
      (T.cuff (perm i)).exists_oriented_full_period (T.simple (perm i)) Bᵢ hdB hnB htB hc
    exact ⟨r, hrtrace, hrlen, hr, hdB, htB, hrcov⟩
  choose r hr using hperiod
  exact ⟨bT, hbT, r, hr⟩

end LowDimensionalTopology.Geometry.Teichmuller
