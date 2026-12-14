/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliLinearizedNeighborhood

/-! The original moduli projection in finite linear quotient coordinates,
including its precise analytic test for scalar functions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
variable (hΓ : LiZhongQC.IsFuchsian Γ) {p : UpperHalfPlane → X}
variable (hp : letI := R.toRiemannAtlas.toChartedSpace;
  LiZhongQC.IsUniformization Γ p)

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "Q" => CompactGenusModuliSpace g
local notation "hfree" =>
  @LiZhongQC.s27g_actsFreely X inferInstance R.toRiemannAtlas.toChartedSpace Γ p hp
local notation "Bers" => TeichmullerSpace.bersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp


open TeichmullerSpace
local notation "hP" => canonicalHandleGroupPresentation g
local notation "G" => gammaBersCoordinates R hg hgenus hΓ hfree hp
local notation "D" => Set.range Bers
local notation "B" => (Equiv.ofInjective Bers (bersCoordinates_injective R hg hgenus hP hΓ hfree hp))

local notation "ρ" => originalModuliBersAction R hg hgenus hΓ hp
local notation "π" => originalModuliAmbientProjection R hg hgenus hΓ hp


/-- In a centered local chart, the analytic test uses just this one open set. -/
theorem originalModuli_pullback_in_chart
    (e : OpenPartialHomeomorph E E) (he : e.source ⊆ D)
    (ha : AnalyticOnNhd ℂ e e.source) (hb : AnalyticOnNhd ℂ e.symm e.target)
    (S : Set Q) (hs : S ⊆ (π ∘ e.symm) '' e.target) (f : Q → ℂ) :
    (∀ z ∈ D, π z ∈ S → AnalyticAt ℂ (f ∘ π) z) ↔
      ∀ w ∈ e.target, π (e.symm w) ∈ S → AnalyticAt ℂ (f ∘ (π ∘ e.symm)) w := by
  constructor
  · intro h w hw hS
    exact (h _ (he (e.map_target hw)) hS).comp (hb w hw)
  intro h z hz hS
  obtain ⟨w, hw, heq⟩ := hs hS
  have hx := e.map_target hw
  change π (e.symm w) = π z at heq
  apply analyticAt_originalModuliPullback_of_sameFiber R hg hgenus hΓ hp f (he hx) hz heq
  have hh := h w hw (heq.symm ▸ hS)
  have hk : AnalyticAt ℂ (f ∘ (π ∘ e.symm)) (e (e.symm w)) := by
    rw [e.right_inv hw]
    exact hh
  apply (hk.comp (ha _ hx)).congr
  filter_upwards [e.open_source.mem_nhds hx] with x hx'
  simp only [Function.comp_apply, e.left_inv hx']

/-- Each original moduli point has a neighborhood presented as an open
quotient of a neighborhood of zero by a finite complex linear group.
All scalar pullback tests coincide on every subset of this neighborhood. -/
theorem exists_originalModuli_linear_quotient (m : Q) :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    ∃ (V : Set E) (K : Subgroup (E ≃L[ℂ] E)) (L : E → Q),
      IsOpen V ∧ (0 : E) ∈ V ∧ L 0 = m ∧ IsOpen (L '' V) ∧
      (K : Set (E ≃L[ℂ] E)).Finite ∧
      (∀ k : K, MapsTo (k : E ≃L[ℂ] E) V V) ∧
      IsOpenQuotientMap (fun x : V => (⟨L x, mem_image_of_mem _ x.property⟩ : L '' V)) ∧
      (∀ x ∈ V, ∀ y ∈ V, L x = L y ↔ ∃ k : K, (k : E ≃L[ℂ] E) x = y) ∧
      ∀ S ⊆ L '' V, ∀ f : Q → ℂ,
        (∀ z ∈ D, π z ∈ S → AnalyticAt ℂ (f ∘ π) z) ↔
          ∀ w ∈ V, L w ∈ S → AnalyticAt ℂ (f ∘ L) w := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  obtain ⟨⟨z, hz⟩, he⟩ := (isQuotientMap_originalModuliBersProjection R hg hgenus hΓ hp).surjective m
  have hm := (originalModuliAmbientProjection_of_mem R hg hgenus hΓ hp z hz).trans he
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨e, hp', hsub, h0, ha, hb, hi, hl, hf⟩ :=
    exists_originalModuli_linearized_neighborhood R hg hgenus hΓ hp a
  let H := MulAction.stabilizer (MappingClassGroup R) a
  have hfin : Finite H := (originalModuliStabilizer_local_orbit R hg hgenus hΓ hp a).1
  let F := (ρ).comp H.subtype
  let J := FiniteAnalytic.derivativeEquivRepresentation F (Bers a)
    (originalModuliStabilizer_fixes R hg hgenus hΓ hp a)
    (originalModuliStabilizer_analytic R hg hgenus hΓ hp a)
  have hJ (χ : H) (w : E) : e (F χ w) = J χ (e w) := hl χ w
  have hq := originalModuli_open_chart_quotient R hg hgenus hΓ hp e hsub
  have hz' : e.symm 0 = Bers a := by rw [← h0, e.left_inv hp']
  refine ⟨e.target, J.range, π ∘ e.symm, e.open_target, h0 ▸ e.map_source hp',
    (congrArg π hz').trans hm, hq.1, finite_range J, ?_, hq.2, ?_,
    originalModuli_pullback_in_chart R hg hgenus hΓ hp e hsub ha hb⟩
  · rintro ⟨_, χ, rfl⟩ x hx
    have he' := e.map_source (hi χ _ (e.map_target hx))
    rw [hJ, e.right_inv hx] at he'
    exact he'
  intro x hx y hy
  rw [Function.comp_apply, Function.comp_apply, hf _ (e.map_target hx) _ (e.map_target hy)]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨⟨J χ, χ, rfl⟩, ?_⟩
    have hh : e (F χ (e.symm x)) = e (e.symm y) := congrArg e hχ
    rw [hJ, e.right_inv hx, e.right_inv hy] at hh
    exact hh
  · rintro ⟨⟨_, χ, rfl⟩, hχ⟩
    refine ⟨χ, e.injOn (hi χ _ (e.map_target hx)) (e.map_target hy) ?_⟩
    rw [hJ, e.right_inv hx, e.right_inv hy]
    exact hχ

end LowDimensionalTopology.Geometry.Teichmuller
