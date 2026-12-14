/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCanonicalPeripheralPair
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedPeripheralStabilizer
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicHomeomorphicLiftTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMappedCuffPeriods
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCuffProjectionHomeomorph
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.ParabolicReflectionPencils

/-!
# The full original peripheral periods of two fixed source words

One coherent source pair supplies two fixed global Fricke words.  On each
actual marked target, the SAME covering lift produces actual intrinsic
pants and the actual full-period representatives of all three original
labelled cuffs.  The third word is the inverse product of the same pair.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius DiscreteGroups

private theorem halfPlane_intertwiner_nontrivial
    (F : ℍ ≃ₜ ℍ) (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (hF : ∀ u, F (A • u) = B • F u) :
    realSLMobius B ≠ 1 := by
  intro hB
  apply hA
  have hact (u : ℍ) : A • u = u := by
    apply F.injective
    rw [hF]
    apply halfPlaneBoundaryPoint_injective
    exact (realSLMobius_action B (F u)).symm.trans (by rw [hB]; rfl)
  simpa only [map_one] using realSLMobius_ext_action A 1 (fun u => by simpa using hact u)

private theorem halfPlane_intertwiner_peripheral_words
    (F : ℍ ≃ₜ ℍ) (A B : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hF : ∀ i u, F (A i • u) = B i • F u) :
    ∀ i : Fin 3, ∀ u,
      F ((![A 0, A 1, (A 1 * A 0)⁻¹] i) • u) =
        (![B 0, B 1, (B 1 * B 0)⁻¹] i) • F u := by
  intro i u
  fin_cases i
  · exact hF 0 u
  · exact hF 1 u
  · change F ((A 1 * A 0)⁻¹ • u) = (B 1 * B 0)⁻¹ • F u
    apply (MulAction.injective (B 1 * B 0))
    change (B 1 * B 0) • F ((A 1 * A 0)⁻¹ • u) =
      (B 1 * B 0) • ((B 1 * B 0)⁻¹ • F u)
    rw [smul_inv_smul]
    calc
      (B 1 * B 0) • F ((A 1 * A 0)⁻¹ • u) =
          F ((A 1 * A 0) • ((A 1 * A 0)⁻¹ • u)) := by
        simp only [mul_smul, hF]
      _ = F u := by rw [smul_inv_smul]

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}

/-- The original intrinsic source pants give two fixed global words whose
same three peripheral words are complete original cuff periods on every
actual marking-compatible target.  The target pants, all cuff clocks and
their full BV lengths are produced from the actual geometric data. -/
theorem OriginalFNIntrinsicPants.exists_fixed_peripheral_word_periods
    (D : OriginalFNIntrinsicPants M C global) :
    ∃ W : Fin 2 → FreeGroup (StandardLabels g),
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (E : X ≃ₜ m.carrier),
        ContinuousMap.Homotopic (ContinuousMap.ofClass E) m.markingMap →
        ∀ (Q : Set m.carrier), E '' C = Q → IsHyperbolicPairOfPants P.model Q →
        ∀ (target : Fin 3 → OriginalClosedGeodesic P.model),
          (∀ i, range (target i).curve = E '' range (global i).curve) →
        ∃ (T : OriginalFNIntrinsicPants P.model Q target) (F : D.Extension ≃ₜ T.Extension),
          T.model = pantsNielsenExtensionModel P.model Q T.seed ∧
          F '' D.kernel = T.kernel ∧ F '' closure D.kernel = closure T.kernel ∧
          (∀ x, T.projection (F x) = E (D.projection x)) ∧
          (∀ i, F '' range (D.cuff i).curve = range (T.cuff i).curve) ∧
          ∃ b : FreeGroupBasis (Fin 2) T.model.group,
            (∀ i : Fin 2, discCayleyMobius
              (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) (W i)) =
                (b i).val) ∧
            ∃ r : Fin 3 → OriginalClosedGeodesic T.model,
              ∀ i : Fin 3,
                let w := ![W 0, W 1, (W 1 * W 0)⁻¹] i
                let A := FreeGroup.lift
                  (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w
                range (r i).curve = range (T.cuff i).curve ∧
                (r i).length = (T.cuff i).length ∧
                Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → T.Extension) ∧
                (∀ u : ℍ, T.model.halfPlaneCover (A • u) = T.model.halfPlaneCover u) ∧
                4 < (Matrix.trace A.val) ^ 2 ∧
                LiZhongQC.Covers T.model.halfPlaneCover A (r i).toLoop := by
  obtain ⟨b₀, A₀, A₁, hb₀, hb₁, _htr₀, _htr₁, _hprod, r₀, hr₀⟩ :=
    D.exists_canonical_coherent_peripheral_pair
  let A : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℝ := ![A₀, A₁]
  have hA (i : Fin 2) : discCayleyMobius (A i) = (b₀ i).val := by
    fin_cases i
    · exact hb₀
    · exact hb₁
  obtain ⟨W, hW⟩ := exists_fixed_original_peripheral_stabilizer_basis
    (hg := hg) (e := e) M C D.seed b₀ A hA
  refine ⟨W, ?_⟩
  intro m P E hE Q hQ hQP target htarget
  obtain ⟨w, f, ρ, hw, hf, _hfC, hword⟩ := hW m P E hE Q hQ
  obtain ⟨T, F, hseed, hmodel, hquot, hK, hcl, hproj, hcuff⟩ :=
    D.exists_actual_homeomorphic_target_transport_of_disc_lift E f hf hQ hQP w hw target htarget
  let C₀ := originalSLDiscCoordinate
  let H : ℍ ≃ₜ ℍ := C₀.trans (f.trans C₀.symm)
  have hHC (u : ℍ) : C₀ (H u) = f (C₀ u) := C₀.apply_symm_apply _
  let B : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℝ := fun i =>
    FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) (W i)
  have hH (i : Fin 2) (u : ℍ) : H (A i • u) = B i • H u := by
    apply C₀.injective
    rw [hHC, ← originalSLDiscHomeomorph_coordinate, (hword i).2,
      ← hHC, originalSLDiscHomeomorph_coordinate]
  have hHfull := halfPlane_intertwiner_peripheral_words H A B hH
  have hsquare (u : ℍ) : T.model.halfPlaneCover (H u) =
      F ((pantsNielsenExtensionModel M C D.seed).halfPlaneCover u) := by
    rw [hmodel]
    change mobiusDomainProjection (pantsNielsenExtensionDomain P.model Q T.seed) (C₀ (H u)) =
      F (mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) (C₀ u))
    rw [hHC]
    exact (hquot (C₀ u)).symm
  let ρ' : pantsNielsenStabilizer M C D.seed ≃* T.model.group :=
    ρ.trans (MulEquiv.subgroupCongr (by rw [hmodel, hseed]; rfl))
  let b := b₀.map ρ'
  have hb (i : Fin 2) : discCayleyMobius (B i) = (b i).val := (hword i).1
  have hperiod (i : Fin 3) :
      let Bᵢ := ![B 0, B 1, (B 1 * B 0)⁻¹] i
      ∃ r : OriginalClosedGeodesic T.model,
        range r.curve = range (T.cuff i).curve ∧ r.length = (T.cuff i).length ∧
        Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → T.Extension) ∧
        (∀ u : ℍ, T.model.halfPlaneCover (Bᵢ • u) = T.model.halfPlaneCover u) ∧
        4 < (Matrix.trace Bᵢ.val) ^ 2 ∧
        LiZhongQC.Covers T.model.halfPlaneCover Bᵢ r.toLoop := by
    let Aᵢ := ![A₀, A₁, (A₁ * A₀)⁻¹] i
    let Bᵢ := ![B 0, B 1, (B 1 * B 0)⁻¹] i
    have hinter (u : ℍ) : H (Aᵢ • u) = Bᵢ • H u := hHfull i u
    have hdeck (u : ℍ) : T.model.halfPlaneCover (Bᵢ • u) = T.model.halfPlaneCover u := by
      obtain ⟨v, rfl⟩ := H.surjective u
      rw [← hinter, hsquare, (hr₀ i).2.2.2.1, hsquare]
    have hAi : realSLMobius Aᵢ ≠ 1 := by
      intro heq
      have ht := hSL_trace_sq_of_projection_one Aᵢ heq
      have hgt := (hr₀ i).2.2.2.2.1
      linarith
    have hBi : realSLMobius Bᵢ ≠ 1 := halfPlane_intertwiner_nontrivial H Aᵢ Bᵢ hAi hinter
    have hfree := original_cuff_covers_or_reverse_of_actual_intertwiner (r₀ i) (T.cuff i)
      (hr₀ i).2.2.1 (T.simple i) F (ContinuousMap.ofClass H) hsquare Aᵢ Bᵢ hinter
      (hr₀ i).2.2.2.2.2 hdeck (by rw [(hr₀ i).1]; exact hcuff i)
    let := T.riemannSurface.toRiemannAtlas.toChartedSpace
    obtain ⟨Γ, hΓ, hp⟩ := T.model.exists_halfPlaneCover_uniformization
    have hBΓ : Bᵢ ∈ Γ := (hΓ Bᵢ).mpr hdeck
    have htBi : 4 < (Matrix.trace Bᵢ.val) ^ 2 := by
      rcases hfree with hc | hc
      · exact (T.cuff i).trace_sq_gt_four_of_actual_covers hp Bᵢ hBΓ hBi hc
      · have hci : LiZhongQC.Covers T.model.halfPlaneCover Bᵢ⁻¹ (T.cuff i).toLoop := by
          simpa only [Path.symm_symm] using covers_reverse hc
        have hni : realSLMobius Bᵢ⁻¹ ≠ 1 := by rw [map_inv]; exact inv_ne_one.mpr hBi
        have ht := (T.cuff i).trace_sq_gt_four_of_actual_covers hp Bᵢ⁻¹ (Γ.inv_mem hBΓ) hni hci
        rwa [hSL_trace_inverse] at ht
    obtain ⟨r, hr, hcov, htrace, hlength⟩ :=
      (T.cuff i).exists_oriented_full_period (T.simple i) Bᵢ hdeck hBi htBi hfree
    exact ⟨r, htrace, hlength, hr, hdeck, htBi, hcov⟩
  choose r hr using hperiod
  refine ⟨T, F, hmodel, hK, hcl, hproj, hcuff, b, hb, r, ?_⟩
  intro i
  have hmatrix :
      FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s))
        (![W 0, W 1, (W 1 * W 0)⁻¹] i) = ![B 0, B 1, (B 1 * B 0)⁻¹] i := by
    fin_cases i
    · rfl
    · rfl
    · change FreeGroup.lift _ ((W 1 * W 0)⁻¹) = (B 1 * B 0)⁻¹
      rw [map_inv, map_mul]
  dsimp only
  rw [hmatrix]
  exact hr i

end LowDimensionalTopology.Geometry.Teichmuller
