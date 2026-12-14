/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGivenPeripheralSigns
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGivenPeripheralNormalization
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.NormalizedPantsKernelEquivalence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenSLCoordinate
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices

/-!
# Compare two specified coherent pairs through their actual original cuffs

The actual given pair on each side is retained in the covering coordinate.
The three full original lengths give a whole analytic pants comparison
whose same SL lift carries the first two specified axes to one another.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius Fuchsian DiscreteGroups

theorem original_peripheral_period_nontrivial
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (ht : 4 < (Matrix.trace A.val) ^ 2) :
    realSLMobius A ≠ 1 := by
  intro h
  have hs := hSL_trace_sq_of_projection_one A h
  linarith

private theorem axis_image_of_projective_conjugate_or_inverse
    (U A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (h : realSLMobius (U * A * U⁻¹) = realSLMobius B ∨
      realSLMobius (U * A⁻¹ * U⁻¹) = realSLMobius B) :
    (fun u : ℍ => U • u) '' (hHyperbolicAxis A (original_peripheral_period_nontrivial A htA) htA).carrier =
      (hHyperbolicAxis B (original_peripheral_period_nontrivial B htB) htB).carrier := by
  have hA := original_peripheral_period_nontrivial A htA
  have hB := original_peripheral_period_nontrivial B htB
  rcases h with h | h
  · have hn := hSL_nontrivial_conjugation A U hA
    have ht : 4 < (Matrix.trace (U * A * U⁻¹).val) ^ 2 := by rwa [hSL_trace_conjugation]
    have he := hHyperbolicAxis_eq_of_realSLMobius_eq (U * A * U⁻¹) B hn hB ht htB h
    rw [← he, hHyperbolicAxis_conjugation, HalfPlaneLine.realGLMap_carrier]
    rfl
  · have hAi : realSLMobius A⁻¹ ≠ 1 := by rw [map_inv]; exact inv_ne_one.mpr hA
    have htAi : 4 < (Matrix.trace (A⁻¹).val) ^ 2 := by rwa [hSL_trace_inverse]
    have hn := hSL_nontrivial_conjugation A⁻¹ U hAi
    have ht : 4 < (Matrix.trace (U * A⁻¹ * U⁻¹).val) ^ 2 := by
      rwa [hSL_trace_conjugation]
    have he := hHyperbolicAxis_eq_of_realSLMobius_eq (U * A⁻¹ * U⁻¹) B hn hB ht htB h
    rw [← he, hHyperbolicAxis_conjugation A⁻¹ U hAi htAi, hHyperbolicAxis_inverse A hA htA,
      HalfPlaneLine.realGLMap_carrier]
    rfl

private theorem projected_kernel_SL_coordinate
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M N : HyperbolicSurfaceModel R) (K : Set X)
    (U : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcover : ∀ u : ℍ, N.halfPlaneCover u = M.halfPlaneCover (U⁻¹ • u))
    (hNE : IsNonElementary M.group)
    (hcore : K = M.discCover ''
      (Subtype.val ⁻¹' (originalHyperbolicDiscGroup M).asFuchsianDisc.nielsenRegion hNE)) :
    ∃ (F : FuchsianDisc N.group) (hNF : IsNonElementary N.group),
      F.carrier = extendedUnitDisc ∧
      N.homeomorph '' K = mobiusDomainProjection
        (unitDiscMobiusInvariantDomain N.group N.invariant) ''
          (Subtype.val ⁻¹' F.nielsenRegion hNF) := by
  obtain ⟨F, hNF, hF, hnew⟩ := M.projected_nielsenRegion_SL_coordinate N U hcover
    (originalHyperbolicDiscGroup M).asFuchsianDisc rfl hNE
  refine ⟨F, hNF, hF, ?_⟩
  rw [hcore, ← hnew, ← Set.image_comp]
  congr 1
  funext u
  exact N.homeomorph.apply_symm_apply _

private theorem isPants_of_same_simple_frontier
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M N : HyperbolicSurfaceModel R) (K : Set X) (hK : IsHyperbolicPairOfPants M K)
    (q : Fin 3 → OriginalClosedGeodesic N)
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hcensus : range (fun i => range (q i).curve) =
      {T | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T}) :
    IsHyperbolicPairOfPants N K := by
  refine ⟨hK.1, hK.2.1, hK.2.2.1, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hcensus.symm ▸ (show connectedComponentIn (frontier K) x ∈
    {T | ∃ y ∈ frontier K, connectedComponentIn (frontier K) y = T} from ⟨x, hx, rfl⟩)
  exact ⟨q i, hq i, hi⟩

/-- Equal FULL original cuff lengths identify the two specified coherent
peripheral axis pairs by the SAME SL lift of the whole actual analytic
comparison. The source and target actual kernels and cuff labels remain. -/
theorem original_given_peripheral_pairs_comparison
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
      ∀ i : Fin 2,
        (fun u : ℍ => V • u) ''
            (hHyperbolicAxis (![D, A, (A * D)⁻¹] (Fin.castLE (by decide : 2 ≤ 3) i))
              (original_peripheral_period_nontrivial _ (htK (Fin.castLE (by decide : 2 ≤ 3) i)))
              (htK (Fin.castLE (by decide : 2 ≤ 3) i))).carrier =
          (hHyperbolicAxis (![E, B, (B * E)⁻¹] (Fin.castLE (by decide : 2 ≤ 3) i))
              (original_peripheral_period_nontrivial _ (htL (Fin.castLE (by decide : 2 ≤ 3) i)))
              (htL (Fin.castLE (by decide : 2 ≤ 3) i))).carrier := by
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
  refine ⟨V, f, hf, hfk, ?_, ?_, ?_, ?_⟩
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
    have htD' : 4 < (Matrix.trace D'.val) ^ 2 := (hq₁ 0).2.2.2.2.1
    have htA' : 4 < (Matrix.trace A'.val) ^ 2 := (hq₁ 1).2.2.2.2.1
    have htE' : 4 < (Matrix.trace E'.val) ^ 2 := (hr₁ 0).2.2.2.2.1
    have htB' : 4 < (Matrix.trace B'.val) ^ 2 := (hr₁ 1).2.2.2.2.1
    have hm₁ (j : Fin 2) :
        (fun u : ℍ => U₁ • u) ''
          (hHyperbolicAxis (![D, A, (A * D)⁻¹] (Fin.castLE (by decide : 2 ≤ 3) j))
            (original_peripheral_period_nontrivial _ (htK (Fin.castLE (by decide) j)))
            (htK (Fin.castLE (by decide) j))).carrier =
          (hHyperbolicAxis (![D', A', (A' * D')⁻¹] (Fin.castLE (by decide : 2 ≤ 3) j))
            (original_peripheral_period_nontrivial _ (by fin_cases j <;> assumption))
            (by fin_cases j <;> assumption)).carrier := by
      apply axis_image_of_projective_conjugate_or_inverse
      fin_cases j
      · change realSLMobius (U₁ * D * U₁⁻¹) = realSLMobius D' ∨
          realSLMobius (U₁ * D⁻¹ * U₁⁻¹) = realSLMobius D'
        rcases hframe₁ with ⟨he, _⟩ | ⟨he, _⟩
        · left
          simpa only [map_mul, map_inv, hDD₁] using congrArg realSLMobius he
        · right
          simpa only [map_mul, map_inv, hDD₁] using congrArg realSLMobius he
      · change realSLMobius (U₁ * A * U₁⁻¹) = realSLMobius A' ∨
          realSLMobius (U₁ * A⁻¹ * U₁⁻¹) = realSLMobius A'
        rcases hframe₁ with ⟨_, he⟩ | ⟨_, he⟩
        · left
          simpa only [map_mul, map_inv, hAA₁] using congrArg realSLMobius he.symm
        · right
          simpa only [map_mul, map_inv, hAA₁] using congrArg realSLMobius he.symm
    have hm₂ (j : Fin 2) :
        (fun u : ℍ => U₂ • u) ''
          (hHyperbolicAxis (![E, B, (B * E)⁻¹] (Fin.castLE (by decide : 2 ≤ 3) j))
            (original_peripheral_period_nontrivial _ (htL (Fin.castLE (by decide) j)))
            (htL (Fin.castLE (by decide) j))).carrier =
          (hHyperbolicAxis (![E', B', (B' * E')⁻¹] (Fin.castLE (by decide : 2 ≤ 3) j))
            (original_peripheral_period_nontrivial _ (by fin_cases j <;> assumption))
            (by fin_cases j <;> assumption)).carrier := by
      apply axis_image_of_projective_conjugate_or_inverse
      fin_cases j
      · change realSLMobius (U₂ * E * U₂⁻¹) = realSLMobius E' ∨
          realSLMobius (U₂ * E⁻¹ * U₂⁻¹) = realSLMobius E'
        rcases hframe₂ with ⟨he, _⟩ | ⟨he, _⟩
        · left
          simpa only [map_mul, map_inv, hEE₁] using congrArg realSLMobius he
        · right
          simpa only [map_mul, map_inv, hEE₁] using congrArg realSLMobius he
      · change realSLMobius (U₂ * B * U₂⁻¹) = realSLMobius B' ∨
          realSLMobius (U₂ * B⁻¹ * U₂⁻¹) = realSLMobius B'
        rcases hframe₂ with ⟨_, he⟩ | ⟨_, he⟩
        · left
          simpa only [map_mul, map_inv, hBB₁] using congrArg realSLMobius he.symm
        · right
          simpa only [map_mul, map_inv, hBB₁] using congrArg realSLMobius he.symm
    have hnorm : ![D', A', (A' * D')⁻¹] = ![E', B', (B' * E')⁻¹] := by rw [hDE, hAB]
    let j : Fin 3 := Fin.castLE (by decide : 2 ≤ 3) i
    let LK := (hHyperbolicAxis (![D, A, (A * D)⁻¹] j)
      (original_peripheral_period_nontrivial _ (htK j)) (htK j)).carrier
    let LL := (hHyperbolicAxis (![E, B, (B * E)⁻¹] j)
      (original_peripheral_period_nontrivial _ (htL j)) (htL j)).carrier
    let CK := hHyperbolicAxis (![D', A', (A' * D')⁻¹] j)
      (original_peripheral_period_nontrivial _ (hq₁ j).2.2.2.2.1) (hq₁ j).2.2.2.2.1
    let CL := hHyperbolicAxis (![E', B', (B' * E')⁻¹] j)
      (original_peripheral_period_nontrivial _ (hr₁ j).2.2.2.2.1) (hr₁ j).2.2.2.2.1
    have hCK : CK = CL := by
      apply hHyperbolicAxis_eq_of_realSLMobius_eq
      rw [hnorm]
    have hmK : (fun u : ℍ => U₁ • u) '' LK = CK.carrier := hm₁ i
    have hmL : (fun u : ℍ => U₂ • u) '' LL = CL.carrier := hm₂ i
    change (fun u : ℍ => V • u) '' LK = LL
    calc
      (fun u : ℍ => V • u) '' LK =
          (fun u : ℍ => U₂⁻¹ • u) '' ((fun u : ℍ => U₁ • u) '' LK) := by
        rw [image_image]
        apply congrArg (fun k : ℍ → ℍ => k '' LK)
        funext u
        exact mul_smul U₂⁻¹ U₁ u
      _ = (fun u : ℍ => U₂⁻¹ • u) '' CK.carrier := congrArg _ hmK
      _ = (fun u : ℍ => U₂⁻¹ • u) '' CL.carrier := congrArg _ (congrArg HalfPlaneLine.carrier hCK)
      _ = LL := by rw [← hmL, image_image]; simp only [inv_smul_smul, image_id']

end LowDimensionalTopology.Geometry.Surfaces
