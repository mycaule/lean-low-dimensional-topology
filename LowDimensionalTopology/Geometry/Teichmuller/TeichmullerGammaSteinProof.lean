/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SteinUniformDomains
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalBersCenteredBoundedCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.NativeGammaHolomorphicCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.NativeGammaHolomorphicSeparation
public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerGammaSigmaCompact
public import LowDimensionalTopology.Geometry.Teichmuller.NativeAhlforsWeillNeighborhood
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Compactness.SigmaCompact

/-! Holomorphic convexity and the three Stein conditions in the original Gamma quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "hfree" => LiZhongQC.s27g_actsFreely hp
local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "G" => gammaBersCoordinates R hg hgenus hΓ hfree hp
local notation "E" => gammaEquiv R hg hgenus hΓ hfree hp
local notation "mΓ" => gammaQCMetricSpace R hg hgenus hΓ hfree hp
local notation "CG" => gammaBersChartedSpace R hg hgenus hΓ hfree hp

local notation "I" => 𝓘(ℂ, Z)

/-- Every closed holomorphic hull stays a uniform distance from the
boundary of the bounded Bers domain. -/
theorem gamma_holomorphic_hull_compact :
    let := R.toRiemannAtlas.toChartedSpace
    let := mΓ
    let := CG
    ∀ K : Set (LiZhongQC.TeichGamma Γ), IsCompact K →
      IsCompact {a | ∀ f : LiZhongQC.TeichGamma Γ → ℂ,
        ContMDiff I 𝓘(ℂ) ω f → (∀ b ∈ K, ‖f b‖ ≤ 1) → ‖f a‖ ≤ 1} := by
  let := R.toRiemannAtlas.toChartedSpace
  let := mΓ
  let := CG
  let : IsManifold I ω (LiZhongQC.TeichGamma Γ) :=
    gammaBers_isManifold R hg hgenus hΓ hfree hp
  dsimp only
  intro K hk
  have hopen := gammaBersCoordinates_isOpenEmbedding R hg hgenus hΓ hfree hp
  have hbound : Bornology.IsBounded (Set.range G) := by
    apply (isBounded_range_bersCoordinates R hg hgenus hΓ hfree hp).subset
    rintro z ⟨a, rfl⟩
    exact ⟨(E).symm a, rfl⟩
  obtain ⟨B, hB, hbound'⟩ := hbound.exists_pos_norm_lt
  have hc (a : Z) (ha : a ∈ Set.range G) : SteinDomain.HasCenter (Set.range G) a := by
    obtain ⟨H, f, g, hfg⟩ := exists_centered_bounded_bersCoordinates R hg hgenus hΓ hp a ha
    exact ⟨BersWeighted.Automorphic H, inferInstance, inferInstance, f, g, hfg⟩
  refine SteinDomain.compact_of_tests hopen hc hB (fun z hz => (hbound' z hz).le) hk ?_ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun hf =>
      isClosed_iInter fun _ => isClosed_le hf.continuous.norm continuous_const
  · intro x hx f hf h1
    have hcomp : ContMDiff I 𝓘(ℂ) ω (f ∘ G) := by
      intro z
      have h : ContMDiffAt I 𝓘(ℂ) ω f (G z) :=
        contMDiffAt_iff_contDiffAt.mpr (hf _ (mem_range_self z)).contDiffAt
      exact h.comp z (gammaBersCoordinates_contMDiff R hg hgenus hΓ hp z)
    exact hx _ hcomp fun z hz => h1 _ (mem_image_of_mem _ hz)

/-- The given Bers atlas and QC topology have all the original Stein properties. -/
theorem teichmullerGammaStein_proved :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    letI := R.t2Space
    letI := R.connectedSpace
    letI := R.compactSpace
    letI := gammaQCMetricSpace R hg hgenus hΓ (LiZhongQC.s27g_actsFreely hp) hp
    letI := gammaBersChartedSpace R hg hgenus hΓ (LiZhongQC.s27g_actsFreely hp) hp
    letI := gammaBers_isManifold R hg hgenus hΓ (LiZhongQC.s27g_actsFreely hp) hp
    SigmaCompactSpace (LiZhongQC.TeichGamma Γ) ∧
    (∀ K : Set (LiZhongQC.TeichGamma Γ), IsCompact K →
      IsCompact {a | ∀ f : LiZhongQC.TeichGamma Γ → ℂ,
        ContMDiff I 𝓘(ℂ) ω f → (∀ b ∈ K, ‖f b‖ ≤ 1) → ‖f a‖ ≤ 1}) ∧
    (∀ a b : LiZhongQC.TeichGamma Γ, a ≠ b →
      ∃ f : LiZhongQC.TeichGamma Γ → ℂ, ContMDiff I 𝓘(ℂ) ω f ∧ f a ≠ f b) ∧
    (∀ a : LiZhongQC.TeichGamma Γ,
      ∃ F : LiZhongQC.TeichGamma Γ → Fin (3 * g - 3) → ℂ,
        ContMDiff I I ω F ∧ Function.Bijective (mfderiv I I F a)) := by
  let := R.toRiemannAtlas.toChartedSpace
  exact ⟨gammaQC_sigmaCompact R hg hgenus hΓ hp,
    gamma_holomorphic_hull_compact R hg hgenus hΓ hp,
    gamma_holomorphic_points_separated R hg hgenus hΓ hp,
    gamma_global_holomorphic_local_coordinates R hg hgenus hΓ hp⟩

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
