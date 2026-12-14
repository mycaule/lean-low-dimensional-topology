/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickeDominatingRay

/-! Discrete added spectra have a simple zero curve disjoint from every zero curve. -/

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

/-- The collar inequality applies even to a sequence of different short
curves. Each one eventually misses any given bounded class. -/
theorem eventually_disjoint_of_short_and_bounded (t : ℕ → T₁) (c : ℕ → A₀)
    (h : Tendsto (fun n => (ℓ (t n) (c n) : ℝ)) atTop (𝓝 0))
    (b : A₀) (B : ℝ) (hb : ∀ᶠ n in atTop, (ℓ (t n) b : ℝ) ≤ B) :
    ∀ᶠ n in atTop, ι (c n) b = 0 := by
  have hh : Tendsto (fun n => Real.sinh ((ℓ (t n) (c n) : ℝ) / 2) * Real.sinh (B / 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_div,Real.sinh_zero,zero_mul] using
      (Real.continuous_sinh.continuousAt.tendsto.comp (h.div_const 2)).mul_const (Real.sinh (B/2))
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),hb] with n hn hB
  by_contra hne
  have hp := markedLengthSpectrum_collar_product R hg hgenus hGeom (c n) b
    (Nat.pos_of_ne_zero hne) (t n)
  exact hn.not_ge (hp.trans (mul_le_mul_of_nonneg_left
    (Real.sinh_le_sinh.mpr (by linarith))
    (Real.sinh_nonneg_iff.mpr (half_pos (ℓ (t n) (c n)).property).le)))

/-- A fixed simple class is pinched along a sequence of genuine marked
points. All the zero classes remain bounded on that same sequence. -/
theorem discrete_remainder_pinches_fixed_curve (a₀ : A₀) (f : V₀) (hf : π₀ f ∈ K₀ a₀)
    (hd : WDiscretelyValued f.val) :
    ∃ (b : A₀) (y : ℕ → T₁), (f.val b : ℝ) = 0 ∧
      Tendsto (fun n => (ℓ (y n) b : ℝ)) atTop (𝓝 0) ∧
      ∀ a, (f.val a : ℝ) = 0 → ∃ B : ℝ, ∀ᶠ n in atTop, (ℓ (y n) a : ℝ) ≤ B := by
  classical
  let hGeom' := closedCurveIntersectionGeometry R hg hgenus
  obtain ⟨t,ht,hs⟩ := exists_discrete_thin_ray R hg hgenus hA hAlt a₀ f hf hd
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have aux (n : ℕ) : ∃ r : W₀, (n : ℝ) ≤ r.val ∧
      ∃ b, (ℓ (t r) b : ℝ) ≤ δ n ∧ (f.val b : ℝ) = 0 := by
    obtain ⟨r,hr,h⟩ := ((eventually_ge_atTop (⟨(n : ℝ)+1,by show (0 : ℝ) < _; positivity⟩ : W₀)).and
      (hs (δ n) (by dsimp [δ]; positivity))).exists
    exact ⟨r,(le_add_of_nonneg_right zero_le_one).trans hr,h⟩
  choose r hr c hc hz using aux
  have htend : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z.val)] with n hn
    exact hn.trans (hr n)
  have hs' : Tendsto (fun n => (ℓ (t (r n)) (c n) : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun n => (ℓ (t (r n)) (c n)).property.le) hc
  obtain ⟨S,hS,_,hmax⟩ := exists_maximal_disjoint_zero_classes R hg hgenus hGeom' f.val
  have hh : ∀ᶠ n in atTop, ∀ a : S, geometricIntersectionNumber R hg hgenus hGeom'
      (c n) a.val = 0 := by
    apply eventually_all.mpr
    intro a
    obtain ⟨B,hB⟩ := ht a.val (hS a.val a.property)
    exact eventually_disjoint_of_short_and_bounded R hg hgenus hGeom' _ c hs' _ B (htend.eventually hB)
  have hmem : ∀ᶠ n in atTop, c n ∈ S :=
    hh.mono fun n h => hmax _ (hz n) (fun a ha => h ⟨a,ha⟩)
  have hex : ∃ b : S, ∃ᶠ n in atTop, c n = b.val := by
    by_contra! hn
    have he : ∀ᶠ n in atTop, ∀ b : S, c n ≠ b.val := eventually_all.mpr hn
    obtain ⟨n,h₁,h₂⟩ := (hmem.and he).exists
    exact h₂ ⟨c n,h₁⟩ rfl
  obtain ⟨b,hb⟩ := hex
  obtain ⟨u,hu,hc'⟩ := extraction_of_frequently_atTop hb
  refine ⟨b.val,fun n => t (r (u n)),hS _ b.property,?_,?_⟩
  · simpa only [Function.comp_def,hc'] using hs'.comp hu.tendsto_atTop
  · intro a ha
    obtain ⟨B,hB⟩ := ht a ha
    exact ⟨B,hu.tendsto_atTop.eventually (htend.eventually hB)⟩

end LowDimensionalTopology.Geometry.Teichmuller
