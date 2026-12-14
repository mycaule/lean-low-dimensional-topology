/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.DiscreteRemainderPinchingSet

/-! Along a dominating ray, all sufficiently short classes eventually belong to a single finite disjoint system. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R
  (Nat.lt_of_succ_le hg) e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

variable (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)

local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hgenus hGeom

local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "C₀" => frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt
local notation "I₀" => frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt
local notation "B₀" => originalThurstonBoundary R hg hgenus hGeom
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "W₀" => Ioi (0 : ℝ)
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
local notation "L₀" => frickeMarkedLengthSpectrum R hg hgenus hA hAlt

local notation "J₀" => Fin (3 * g - 3)
local notation "L₁" => J₀ → EssentialSimpleCircle X

local notation "j₀" => projectiveIntersectionSpectrum R hg hgenus hGeom
local notation "K₀" => (fun a₀ => C₀ a₀ \ range (I₀ a₀))


local notation "N₀" => NonnegativeSpectrum X
local notation "D₀" => nativeNonnegativeLengthImage R hg hgenus hA hAlt
local notation "Y₀" => nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt

local notation "M₁" => ClosedHyperbolicSurface.model (ClosedRiemannSurface.hyperbolicOfGenusGeTwo R hg hgenus)
local notation "P₁" => (J₀ → Ioi (0 : ℝ)) × (J₀ → ℝ)


set_option quotPrecheck false in
local notation "T₁" => TeichmullerSpace.{0,0} R
local notation "ℓ" => markedLengthSpectrum R hg hgenus

theorem small_avoids_finite_test (F : Finset A₀) (C : A₀ → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : T₁, (∀ b ∈ F, (ℓ t b : ℝ) ≤ C b) →
      ∀ a, (ℓ t a : ℝ) ≤ δ → ∀ b ∈ F, ι a b = 0 := by
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b : F, Real.sinh (δ/2) * Real.sinh (C b / 2) < 1 := by
    apply eventually_all.mpr
    intro b
    have hc : Continuous (fun δ : ℝ => Real.sinh (δ/2) * Real.sinh (C b / 2)) := by fun_prop
    exact (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (gt_mem_nhds (by simp))
  obtain ⟨δ,hδ,h⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and he).exists
  refine ⟨δ,hδ,?_⟩
  intro t ht a ha b hb
  by_contra hn
  have hp := markedLengthSpectrum_collar_product R hg hgenus hGeom a b (Nat.pos_of_ne_zero hn) t
  exact (h ⟨b,hb⟩).not_ge (hp.trans (mul_le_mul
    (Real.sinh_le_sinh.mpr (by linarith))
    (Real.sinh_le_sinh.mpr (by linarith [ht b hb]))
    (Real.sinh_nonneg_iff.mpr (half_pos (ℓ t b).property).le)
    (Real.sinh_nonneg_iff.mpr (half_pos (show 0 < δ from hδ)).le)))

/-- All sufficiently short curves are among the isolated zero classes,
uniformly over the whole tail. The systole outside these classes stays
bounded away from zero. The bound does not depend on the curve. -/
theorem discrete_remainder_uniform_pinching (a₀ : A₀) (f : V₀) (hf : π₀ f ∈ K₀ a₀)
    (hd : WDiscretelyValued f.val) :
    ∃ (t : W₀ → T₁) (C : A₀ → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ᶠ r : W₀ in atTop, (∀ b, r.val * (f.val b : ℝ) ≤ (ℓ (t r) b : ℝ) ∧
        (ℓ (t r) b : ℝ) ≤ r.val * (f.val b : ℝ) + C b) ∧
        ∀ b, (ℓ (t r) b : ℝ) ≤ δ → b ∈ isolatedZeroClasses R hg hgenus hGeom f.val) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∃ b ∈ isolatedZeroClasses R hg hgenus hGeom f.val,
        (ℓ (t r) b : ℝ) ≤ ε := by
  obtain ⟨t,C,ht⟩ := exists_fricke_dominating_ray R hg hgenus hA hAlt a₀ f hf
  obtain ⟨F,hF,hdet⟩ := finite_isolatedZeroClasses_test R hg hgenus hGeom f.val
  obtain ⟨δ,hδ,havoid⟩ := small_avoids_finite_test R hg hgenus hGeom F C
  have he : ∀ᶠ r in atTop, ∀ b, (ℓ (t r) b : ℝ) ≤ δ →
      b ∈ isolatedZeroClasses R hg hgenus hGeom f.val := by
    filter_upwards [ht,discrete_dominating_metric_thin R hg hgenus hA hAlt a₀ f hf hd δ hδ]
      with r hr h
    have hh (b) (hb : b ∈ F) : (ℓ (t r) b : ℝ) ≤ C b := by
      simpa only [hF b hb,mul_zero,zero_add] using (hr b).2
    intro b hb
    exact hdet b ((h (t r) (fun a => (hr a).1)).2 b hb) (havoid (t r) hh b hb)
  refine ⟨t,C,δ,hδ,ht.and he,?_⟩
  intro ε hε
  filter_upwards [ht,he,discrete_dominating_metric_thin R hg hgenus hA hAlt a₀ f hf hd
    (min δ ε) (lt_min hδ hε)] with r hr h h'
  obtain ⟨b,hb⟩ := (h' (t r) fun a => (hr a).1).1
  exact ⟨b,h b (hb.trans (min_le_left _ _)),hb.trans (min_le_right _ _)⟩

end LowDimensionalTopology.Geometry.Teichmuller
