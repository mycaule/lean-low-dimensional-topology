module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalChordLiftSimplicity
public import LowDimensionalTopology.Geometry.DiscreteGroups.LimitSet.MobiusEndpointDensity

/-!
# Native ideal endpoints of the actual periodic chord lifts

Compact-uniform Möbius dynamics on one actual period gives the limits of the
entire lifted line. The attracting and repelling labels remain those of the
supplied normalized canonical model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation
open Hyperbolic Mobius

private theorem equivariant_line_forward_limit
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hA : MobiusLoxodromic (realSLMobius A))
    {ξ η : ExtendedComplex} (hpair : IsMobiusAttractingRepellingPair (realSLMobius A) ξ η)
    (hη : η ∈ halfPlaneIdealBoundary) (a : ℝ → ℍ) (ha : Continuous a)
    (hper : ∀ t, a (t + 1) = A • a t) :
    Tendsto (fun t => ((a t : ℂ) : ExtendedComplex)) atTop (𝓝 ξ) := by
  let K : Set ExtendedComplex := (fun t : ℝ => ((a t : ℂ) : ExtendedComplex)) '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image
    (OnePoint.continuous_coe.comp (UpperHalfPlane.continuous_coe.comp ha))
  have hηK : η ∉ K := by
    rintro ⟨t, _ht, he⟩
    have hbound : ((a t : ℂ) : ExtendedComplex) ∈ halfPlaneIdealBoundary := by
      change ((a t : ℂ) : ExtendedComplex) = η at he
      rw [he]
      exact hη
    exact (a t).im_ne_zero ((coe_mem_halfPlaneIdealBoundary (a t : ℂ)).mp hbound)
  have hu := (mobiusIteratesConvergeUniformlyOn_iff (realSLMobius A) ξ K).mp
    (DiscreteGroups.IsMobiusAttractingRepellingPair.uniformlyOn hpair hA K hK hηK)
  rw [tendsto_def]
  intro V hV
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu V hV)
  apply eventually_atTop.mpr
  refine ⟨(N : ℝ), ?_⟩
  intro t ht
  let n := ⌊t⌋₊
  have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht
  have hn : N ≤ n := Nat.le_floor ht
  have hs : t - (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht0), by linarith [Nat.lt_floor_add_one t]⟩
  have hpoint := hN n hn (((a (t - (n : ℝ))) : ℂ) : ExtendedComplex)
    ⟨t - (n : ℝ), hs, rfl⟩
  have hshift : A ^ n • a (t - (n : ℝ)) = a t := by
    simpa only [zpow_natCast, Int.cast_natCast, sub_add_cancel] using
      equivariant_line_zpow A a hper (n : ℤ) (t - (n : ℝ))
  change ((realSLMobius A ^ n).val (((a (t - (n : ℝ))) : ℂ) : ExtendedComplex)) ∈ V at hpoint
  rw [← map_pow, realSLMobius_action, hshift] at hpoint
  exact hpoint

/-- Both native ideal endpoints of a genuine equivariant line are its supplied
attracting and repelling boundary labels. -/
theorem equivariant_line_ideal_endpoints
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hA : MobiusLoxodromic (realSLMobius A))
    {ξ η : ExtendedComplex} (hpair : IsMobiusAttractingRepellingPair (realSLMobius A) ξ η)
    (hξ : ξ ∈ halfPlaneIdealBoundary) (hη : η ∈ halfPlaneIdealBoundary)
    (a : ℝ → ℍ) (ha : Continuous a) (hper : ∀ t, a (t + 1) = A • a t) :
    Tendsto (fun t => ((a t : ℂ) : ExtendedComplex)) atTop (𝓝 ξ) ∧
      Tendsto (fun t => ((a t : ℂ) : ExtendedComplex)) atBot (𝓝 η) := by
  refine ⟨equivariant_line_forward_limit A hA hpair hη a ha hper, ?_⟩
  have hAi : MobiusLoxodromic (realSLMobius A⁻¹) := by
    rw [map_inv]
    exact DiscreteGroups.mobiusLoxodromic_inv hA
  have hpairi : IsMobiusAttractingRepellingPair (realSLMobius A⁻¹) η ξ := by
    rw [map_inv]
    exact DiscreteGroups.IsMobiusAttractingRepellingPair.inverse hpair
  have hrev : ∀ t, a (-(t + 1)) = A⁻¹ • a (-t) := by
    intro t
    apply (MulAction.toPerm A).injective
    change A • a (-(t + 1)) = A • (A⁻¹ • a (-t))
    rw [smul_inv_smul, ← hper]
    congr 1
    ring
  have hlim := equivariant_line_forward_limit A⁻¹ hAi hpairi hξ
    (fun t => a (-t)) (ha.comp continuous_neg) hrev
  simpa only [Function.comp_def, neg_neg] using hlim.comp tendsto_neg_atBot_atTop

private theorem attracting_pair_ne_one {f : complexMobiusGroup}
    {ξ η : ExtendedComplex} (h : IsMobiusAttractingRepellingPair f ξ η) : f ≠ 1 := by
  classical
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({ξ, η} : Finset ExtendedComplex)
  have hz' : z ≠ ξ ∧ z ≠ η := by simpa using hz
  intro hf
  have hlim := h.2.2.2.1 z hz'.2
  rw [hf] at hlim
  have hconst : Tendsto (fun _ : ℕ => z) atTop (𝓝 ξ) := by simpa using hlim
  exact hz'.1 (tendsto_nhds_unique tendsto_const_nhds hconst)

end LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius CanonicalAxisSeparation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

private theorem generator_hyperbolic_of_attracting
    (P : NormalizedCanonicalFuchsianModel hg e m) (d : Edge g)
    {ξ : ExtendedComplex} (hξ : MobiusAttractiveFixedPoint (realSLMobius (P.matrices d)) ξ) :
    MobiusHyperbolic (realSLMobius (P.matrices d)) := by
  let := m.surface.toRiemannSurface.toRiemannAtlas.toChartedSpace
  let := m.surface.compactSpace
  obtain ⟨η, hpair⟩ := hξ
  have hn := attracting_pair_ne_one hpair
  obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
  have hmem : P.matrices d ∈ Γ := by
    apply (hΓ _).mpr
    intro z
    rw [P.represents]
    exact deck.proj_smul _ z
  have h1 : P.matrices d ≠ 1 := fun he => hn (by rw [he, map_one])
  have hm1 : P.matrices d ≠ -1 := fun he => hn (by rw [he, realSLMobius_neg, map_one])
  have ht := LiZhongQC.s27f_hyp hp hmem h1 hm1
  apply (realSLMobius_hyperbolic_iff _ hn).mpr
  rw [Matrix.trace_fin_two]
  nlinarith [sq_abs (P.matrices d 0 0 + P.matrices d 1 1)]

/-- The actual first chord runs from infinity to zero. The second chord runs
between the actual beta-images of the final alpha's labelled fixed points. -/
theorem last_chord_lifts_ideal_endpoints (P : NormalizedCanonicalFuchsianModel hg e m)
    (a b : C(ℝ, ℍ))
    (ha : ∀ t, a (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • a t)
    (hb : ∀ t, b (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)) *
      P.matrices (finalHandle hg, (0 : Fin 2)) *
      (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹) • b t) :
    ∃ r : ExtendedComplex,
      IsMobiusAttractingRepellingPair (realSLMobius (P.matrices (finalHandle hg, 0))) (1 : ℂ) r ∧
      r ∈ halfPlaneIdealBoundary ∧
      Tendsto (fun t => ((a t : ℂ) : ExtendedComplex)) atTop (𝓝 (0 : ℂ)) ∧
      Tendsto (fun t => ((a t : ℂ) : ExtendedComplex)) atBot (𝓝 ∞) ∧
      Tendsto (fun t => ((b t : ℂ) : ExtendedComplex)) atTop
        (𝓝 ((realSLMobius (P.matrices (finalHandle hg, 1))).val (1 : ℂ))) ∧
      Tendsto (fun t => ((b t : ℂ) : ExtendedComplex)) atBot
        (𝓝 ((realSLMobius (P.matrices (finalHandle hg, 1))).val r)) := by
  let A := P.matrices (finalHandle hg, (0 : Fin 2))
  let B := P.matrices (finalHandle hg, (1 : Fin 2))
  obtain ⟨r, hr⟩ := P.alpha_attracting
  have hA : MobiusHyperbolic (realSLMobius A) :=
    P.generator_hyperbolic_of_attracting _ ⟨r, hr⟩
  have hB : MobiusHyperbolic (realSLMobius B) :=
    P.generator_hyperbolic_of_attracting _ ⟨(0 : ℂ), P.beta_attracting_repelling⟩
  have hAt : 4 < (Matrix.trace A.val) ^ 2 := (realSLMobius_hyperbolic_iff A hA.1.1).mp hA
  have hrboundary : r ∈ halfPlaneIdealBoundary :=
    realSLMobius_hyperbolic_fixed_boundary A hAt r hr.2.2.1
  have h1boundary : ((1 : ℂ) : ExtendedComplex) ∈ halfPlaneIdealBoundary := by
    simp [coe_mem_halfPlaneIdealBoundary]
  have hBi : MobiusLoxodromic (realSLMobius B⁻¹) := by
    rw [map_inv]
    exact DiscreteGroups.mobiusLoxodromic_inv hB.1
  have hBipair : IsMobiusAttractingRepellingPair (realSLMobius B⁻¹) (0 : ℂ) ∞ := by
    rw [map_inv]
    exact DiscreteGroups.IsMobiusAttractingRepellingPair.inverse P.beta_attracting_repelling
  obtain ⟨hap, ham⟩ := equivariant_line_ideal_endpoints B⁻¹ hBi hBipair
    ((coe_mem_halfPlaneIdealBoundary (0 : ℂ)).mpr (by simp))
    (by simp [halfPlaneIdealBoundary]) a a.continuous ha
  have hD : MobiusLoxodromic (realSLMobius (B * A * B⁻¹)) := by
    rw [map_mul, map_mul, map_inv]
    exact mobiusLoxodromic_conjugation_forward _ _ hA.1
  have hDpair : IsMobiusAttractingRepellingPair (realSLMobius (B * A * B⁻¹))
      ((realSLMobius B).val (1 : ℂ)) ((realSLMobius B).val r) := by
    rw [map_mul, map_mul, map_inv]
    exact hr.conjugation (realSLMobius B)
  obtain ⟨hbp, hbm⟩ := equivariant_line_ideal_endpoints (B * A * B⁻¹) hD hDpair
    (realSLMobius_maps_boundary B h1boundary) (realSLMobius_maps_boundary B hrboundary)
    b b.continuous hb
  exact ⟨r, hr, hrboundary, hap, ham, hbp, hbm⟩

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
