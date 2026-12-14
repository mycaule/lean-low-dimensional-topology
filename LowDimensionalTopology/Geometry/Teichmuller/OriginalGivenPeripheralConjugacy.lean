/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGivenPeripheralComparison
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalGivenPeripheralComparison

/-! Retain the simultaneous generator conjugacy hidden by the axis-only
comparison. The same actual whole analytic map and the same SL lift either
conjugate both specified generators or conjugate both actual inverses.
The two branch choices are never made independently. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups

set_option maxHeartbeats 1800000 in
/-- Equal actual full cuff lengths produce a whole analytic comparison
retaining the simultaneous conjugacy alternative for the exact two supplied
peripheral generators, as well as their actual complete axis images. -/
theorem original_given_peripheral_pairs_comparison_with_conjugacy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (K : Set X) (L : Set Y)
    (hK : IsHyperbolicPairOfPants M K) (hL : IsHyperbolicPairOfPants N L)
    (hNEK : IsNonElementary M.group) (hNEL : IsNonElementary N.group)
    (hcoreK : K = M.discCover ''
      (Subtype.val ⁻¹' (originalHyperbolicDiscGroup M).asFuchsianDisc.nielsenRegion hNEK))
    (hcoreL : L = N.discCover ''
      (Subtype.val ⁻¹' (originalHyperbolicDiscGroup N).asFuchsianDisc.nielsenRegion hNEL))
    (bK : FreeGroupBasis (Fin 2) M.group) (bL : FreeGroupBasis (Fin 2) N.group)
    (D A E B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hD : discCayleyMobius D = (bK 0).val) (hA : discCayleyMobius A = (bK 1).val)
    (hE : discCayleyMobius E = (bL 0).val) (hB : discCayleyMobius B = (bL 1).val)
    (q : Fin 3 → OriginalClosedGeodesic M) (r : Fin 3 → OriginalClosedGeodesic N)
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : ∀ i, Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → Y))
    (hqdistinct : Function.Injective (fun i => range (q i).curve))
    (hrdistinct : Function.Injective (fun i => range (r i).curve))
    (hqcensus : range (fun i => range (q i).curve) =
      {T | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T})
    (hrcensus : range (fun i => range (r i).curve) =
      {T | ∃ y ∈ frontier L, connectedComponentIn (frontier L) y = T})
    (hlen : ∀ i, (q i).length = (r i).length)
    (htK : ∀ i, 4 < (Matrix.trace (![D, A, (A * D)⁻¹] i).val) ^ 2)
    (htL : ∀ i, 4 < (Matrix.trace (![E, B, (B * E)⁻¹] i).val) ^ 2)
    (hcovK : ∀ i, LiZhongQC.Covers M.halfPlaneCover (![D, A, (A * D)⁻¹] i) (q i).toLoop)
    (hcovL : ∀ i, LiZhongQC.Covers N.halfPlaneCover (![E, B, (B * E)⁻¹] i) (r i).toLoop) :
    ∃ (V : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : X ≃ₜ Y),
      RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas f ∧
      f '' K = L ∧ f '' closure K = closure L ∧
      (∀ u : ℍ, N.halfPlaneCover (V • u) = f (M.halfPlaneCover u)) ∧
      (∀ i, f '' range (q i).curve = range (r i).curve) ∧
      (∀ i : Fin 2,
        (fun u : ℍ => V • u) ''
            (hHyperbolicAxis (![D, A, (A * D)⁻¹] (Fin.castLE (by decide : 2 ≤ 3) i))
              (original_peripheral_period_nontrivial _ (htK (Fin.castLE (by decide : 2 ≤ 3) i)))
              (htK (Fin.castLE (by decide : 2 ≤ 3) i))).carrier =
          (hHyperbolicAxis (![E, B, (B * E)⁻¹] (Fin.castLE (by decide : 2 ≤ 3) i))
              (original_peripheral_period_nontrivial _ (htL (Fin.castLE (by decide : 2 ≤ 3) i)))
              (htL (Fin.castLE (by decide : 2 ≤ 3) i))).carrier) ∧
      ((realSLMobius (V * D * V⁻¹) = realSLMobius E ∧
          realSLMobius (V * A * V⁻¹) = realSLMobius B) ∨
        (realSLMobius (V * D⁻¹ * V⁻¹) = realSLMobius E ∧
          realSLMobius (V * A⁻¹ * V⁻¹) = realSLMobius B)) := by
  obtain ⟨D₁, A₁, hbD₁, hbA₁, hDD₁, hAA₁, htrD₁, htrA₁, hprod₁, hper₁⟩ :=
    original_given_peripheral_pair_signs M K bK D A hD hA q hq hqdistinct hqcensus htK hcovK
  obtain ⟨E₁, B₁, hbE₁, hbB₁, hEE₁, hBB₁, htrE₁, htrB₁, hprod₂, hper₂⟩ :=
    original_given_peripheral_pair_signs N L bL E B hE hB r hr hrdistinct hrcensus htL hcovL
  obtain ⟨U₁, M₁, κ, hκ, A', hcover₁, _hgroup₁, hframe₁, hrow₁, hattr₁,
      _hc₁, _hroot₁, _hrootlt₁, htr₁, hprod₁', b₁, hbD', hbA', q₁, hq₁⟩ :=
    original_given_peripheral_pair_normalization M bK D₁ A₁ hbD₁ hbA₁ htrD₁ htrA₁ hprod₁ q hq
      (fun i => (hper₁ i).1) (fun i => (hper₁ i).2.1) (fun i => (hper₁ i).2.2)
  obtain ⟨U₂, N₁, τ, hτ, B', hcover₂, _hgroup₂, hframe₂, hrow₂, hattr₂,
      _hc₂, _hroot₂, _hrootlt₂, htr₂, hprod₂', b₂, hbE', hbB', r₁, hr₁⟩ :=
    original_given_peripheral_pair_normalization N bL E₁ B₁ hbE₁ hbB₁ htrE₁ htrB₁ hprod₂ r hr
      (fun i => (hper₂ i).1) (fun i => (hper₂ i).2.1) (fun i => (hper₂ i).2.2)
  let D' := pantsPositiveDiagonal κ (by linarith)
  let E' := pantsPositiveDiagonal τ (by linarith)
  have hq₁census : range (fun i => range (q₁ i).curve) =
      {T | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T} := by
    rw [show (fun i => range (q₁ i).curve) = (fun i => range (q i).curve) from
      funext (fun i => (hq₁ i).1)]
    exact hqcensus
  have hr₁census : range (fun i => range (r₁ i).curve) =
      {T | ∃ x ∈ frontier L, connectedComponentIn (frontier L) x = T} := by
    rw [show (fun i => range (r₁ i).curve) = (fun i => range (r i).curve) from
      funext (fun i => (hr₁ i).1)]
    exact hrcensus
  have hKM₁ := isPants_of_same_simple_frontier M M₁ K hK q₁ (fun i => (hq₁ i).2.2.1) hq₁census
  have hLN₁ := isPants_of_same_simple_frontier N N₁ L hL r₁ (fun i => (hr₁ i).2.2.1) hr₁census
  obtain ⟨F₁, hNF₁, hF₁, hcore₁⟩ := projected_kernel_SL_coordinate M M₁ K U₁ hcover₁ hNEK hcoreK
  obtain ⟨F₂, hNF₂, hF₂, hcore₂⟩ := projected_kernel_SL_coordinate N N₁ L U₂ hcover₂ hNEL hcoreL
  have hgen₁ : M₁.group = Subgroup.closure {discCayleyMobius D', discCayleyMobius A'} := by
    rw [hbD', hbA']
    exact (free_basis_pair_closure M₁.group b₁).symm
  have hgen₂ : N₁.group = Subgroup.closure {discCayleyMobius E', discCayleyMobius B'} := by
    rw [hbE', hbB']
    exact (free_basis_pair_closure N₁.group b₂).symm
  have hlength (i : Fin 3) : (q₁ i).length = (r₁ i).length :=
    (hq₁ i).2.1.trans ((hlen i).trans (hr₁ i).2.1.symm)
  obtain ⟨hDE, hAB⟩ := normalizedPeripheralPair_eq_of_original_lengths M₁ N₁ κ τ hκ hτ
    D' E' A' B' rfl rfl hrow₁ hrow₂ hattr₁ hattr₂ htr₁ htr₂ hprod₁' hprod₂'
    q₁ r₁ hlength (fun i => (hq₁ i).2.2.2.1) (fun i => (hr₁ i).2.2.2.1)
      (fun i => (hq₁ i).2.2.2.2.1) (fun i => (hr₁ i).2.2.2.2.1)
      (fun i => (hq₁ i).2.2.2.2.2) (fun i => (hr₁ i).2.2.2.2.2)
  obtain ⟨_hgroup, f, hf, hfk, hfcov, hflabel, _hconf⟩ :=
    normalizedPantsKernel_equivalence_of_original_lengths M₁ N₁ K L hKM₁ hLN₁
      F₁ F₂ hF₁ hF₂ hNF₁ hNF₂ hcore₁ hcore₂ κ τ hκ hτ D' E' A' B' rfl rfl
      hrow₁ hrow₂ hattr₁ hattr₂ htr₁ htr₂ hprod₁' hprod₂' hgen₁ hgen₂ q₁ r₁ hlength
      (fun i => (hq₁ i).2.2.2.1) (fun i => (hr₁ i).2.2.2.1)
      (fun i => (hq₁ i).2.2.2.2.1) (fun i => (hr₁ i).2.2.2.2.1)
      (fun i => (hq₁ i).2.2.2.2.2) (fun i => (hr₁ i).2.2.2.2.2)
  let V := U₂⁻¹ * U₁
  have htransport (X Y : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (h : U₁ * X * U₁⁻¹ = U₂ * Y * U₂⁻¹) : V * X * V⁻¹ = Y := by
    calc
      V * X * V⁻¹ = U₂⁻¹ * (U₁ * X * U₁⁻¹) * U₂ := by dsimp only [V]; group
      _ = U₂⁻¹ * (U₂ * Y * U₂⁻¹) * U₂ := by rw [h]
      _ = Y := by group
  have hinvert (X Y : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (h : V * X * V⁻¹ = Y) : V * X⁻¹ * V⁻¹ = Y⁻¹ := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (fun Z => Z⁻¹) h
  have hboth :
      (realSLMobius (V * D * V⁻¹) = realSLMobius E ∧
        realSLMobius (V * A * V⁻¹) = realSLMobius B) ∨
      (realSLMobius (V * D⁻¹ * V⁻¹) = realSLMobius E ∧
        realSLMobius (V * A⁻¹ * V⁻¹) = realSLMobius B) := by
    rcases hframe₁ with hsource | hsource
    · rcases hframe₂ with htarget | htarget
      · left
        constructor
        · have hh := htransport D₁ E₁ (hsource.1.trans (hDE.trans htarget.1.symm))
          simpa only [map_mul, map_inv, hDD₁, hEE₁] using congrArg realSLMobius hh
        · have hh := htransport A₁ B₁ (hsource.2.symm.trans (hAB.trans htarget.2))
          simpa only [map_mul, map_inv, hAA₁, hBB₁] using congrArg realSLMobius hh
      · right
        constructor
        · have hh := hinvert D₁ E₁⁻¹
            (htransport D₁ E₁⁻¹ (hsource.1.trans (hDE.trans htarget.1.symm)))
          simpa only [inv_inv, map_mul, map_inv, hDD₁, hEE₁] using congrArg realSLMobius hh
        · have hh := hinvert A₁ B₁⁻¹
            (htransport A₁ B₁⁻¹ (hsource.2.symm.trans (hAB.trans htarget.2)))
          simpa only [inv_inv, map_mul, map_inv, hAA₁, hBB₁] using congrArg realSLMobius hh
    · rcases hframe₂ with htarget | htarget
      · right
        constructor
        · have hh := htransport D₁⁻¹ E₁ (hsource.1.trans (hDE.trans htarget.1.symm))
          simpa only [map_mul, map_inv, hDD₁, hEE₁] using congrArg realSLMobius hh
        · have hh := htransport A₁⁻¹ B₁ (hsource.2.symm.trans (hAB.trans htarget.2))
          simpa only [map_mul, map_inv, hAA₁, hBB₁] using congrArg realSLMobius hh
      · left
        constructor
        · have hh := hinvert D₁⁻¹ E₁⁻¹
            (htransport D₁⁻¹ E₁⁻¹ (hsource.1.trans (hDE.trans htarget.1.symm)))
          simpa only [inv_inv, map_mul, map_inv, hDD₁, hEE₁] using congrArg realSLMobius hh
        · have hh := hinvert A₁⁻¹ B₁⁻¹
            (htransport A₁⁻¹ B₁⁻¹ (hsource.2.symm.trans (hAB.trans htarget.2)))
          simpa only [inv_inv, map_mul, map_inv, hAA₁, hBB₁] using congrArg realSLMobius hh
  refine ⟨V, f, hf, hfk, ?_, ?_, ?_, ?_, hboth⟩
  · rw [f.image_closure, hfk]
  · intro u
    calc
      N.halfPlaneCover (V • u) = N₁.halfPlaneCover (U₁ • u) := by
        simpa only [V, mul_smul] using (hcover₂ (U₁ • u)).symm
      _ = f (M₁.halfPlaneCover (U₁ • u)) := (hfcov _).symm
      _ = f (M.halfPlaneCover u) := by rw [hcover₁, inv_smul_smul]
  · intro i
    rw [← (hq₁ i).1, hflabel, (hr₁ i).1]
  · intro i
    apply axis_image_of_projective_conjugate_or_inverse
    rcases hboth with h | h
    · fin_cases i
      · exact Or.inl h.1
      · exact Or.inl h.2
    · fin_cases i
      · exact Or.inr h.1
      · exact Or.inr h.2

end LowDimensionalTopology.Geometry.Surfaces
