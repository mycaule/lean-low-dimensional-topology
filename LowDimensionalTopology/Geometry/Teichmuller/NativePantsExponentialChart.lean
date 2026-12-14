/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsBoundaryCollar
public import LowDimensionalTopology.Geometry.Teichmuller.ExponentialCollarHeight

/-! The exponential local chart from the sum of pants and two transverse blocks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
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

variable {κ : Type*} [Fintype κ] [Nonempty κ] (L : κ → EssentialSimpleCircle X)
local notation "D₁" => nativeNonnegativeLengthImage R hg hgenus hA hAlt
local notation "U₁" => pantsIntersectionSpectrumDomain R hg hgenus hGeom L
local notation "D₀" => nativePantsThickProjectiveDomain R hg hgenus hA hAlt L
local notation "W₁" => nativePantsBoundaryDomain R hg hgenus L hGeom
local notation "T₀" => nativePantsThickFrickeDomain R hg hgenus hA hAlt L

variable (τ₀ τ₁ : κ → EssentialSimpleFreeClass X)

/-- Sum the three actual coordinate blocks, retaining repetitions. -/
def pantsThreeBlockSum (v : NonnegativeSpectrum X) : ℝ :=
  testMass Finset.univ (fun j => (L j).freeClass) v +
    testMass Finset.univ τ₀ v + testMass Finset.univ τ₁ v

omit [Nonempty κ] in
theorem pantsThreeBlockSum_scale (c : W₀) (v : NonnegativeSpectrum X) :
    pantsThreeBlockSum L τ₀ τ₁ (scaleNonnegativeSpectrumPositive c v) =
      c.val * pantsThreeBlockSum L τ₀ τ₁ v := by
  simp only [pantsThreeBlockSum, testMass_scale, mul_add]

/-- The explicit exponential height, including its zero section. No
independence of the two transverse blocks is required. -/
theorem exists_nativePants_exponential_embedding (q : D₁ ≃ₜ U₁)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (hb : ∀ b : A₀, ∃ C : ℝ, ∀ x : D₁, (∀ j, 1 < (x.val (L j).freeClass : ℝ)) →
      ((q x).val b : ℝ) ≤ x.val b ∧ (x.val b : ℝ) ≤ (q x).val b + C)
    (a₀ : A₀) :
    ∃ φ : (D₀ a₀ ∪ W₁ : Set (P₀)) → W₁ × Ico (0 : ℝ) 1,
      IsEmbedding φ ∧
      (∀ w : W₁, φ ⟨w.val, Or.inr w.property⟩ = (w, ⟨0, le_rfl, zero_lt_one⟩)) ∧
      ∀ x : D₀ a₀,
        let y := q (nativePantsProjectiveLengthRestriction R hg hgenus hA hAlt L a₀ x).val
        let p := φ ⟨x.val, Or.inl x.property⟩
        p.1.val = π₀ ⟨y.val, y.property.1.2⟩ ∧
          p.2.val = Real.exp (-pantsThreeBlockSum L τ₀ τ₁ y.val) := by
  let a := fun j => (L j).freeClass
  let σ := fun w : W₁ => finiteSpectrumMinSection Finset.univ Finset.univ_nonempty a
    ⟨w.val, w.property.2⟩
  let m := fun w : W₁ => pantsThreeBlockSum L τ₀ τ₁ (σ w).val
  have hc : Continuous σ :=
    (continuous_finiteSpectrumMinSection Finset.univ Finset.univ_nonempty a).comp
      (continuous_subtype_val.subtype_mk _)
  have hm : Continuous m :=
    (((continuous_testMass Finset.univ a).add (continuous_testMass Finset.univ τ₀)).add
      (continuous_testMass Finset.univ τ₁)).comp (continuous_subtype_val.comp hc)
  have hp (w : W₁) : 0 < m w := by
    have hu : σ w ∈ positiveFiniteSpectrumDomain Finset.univ a :=
      finiteSpectrumMinSection_mem Finset.univ Finset.univ_nonempty a _
    have hpos : 0 < testMass Finset.univ a (σ w).val := Finset.sum_pos hu Finset.univ_nonempty
    have hn (b : κ → EssentialSimpleFreeClass X) : 0 ≤ testMass Finset.univ b (σ w).val :=
      Finset.sum_nonneg fun j _ => ((σ w).val (b j)).property
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hpos (hn τ₀)) (hn τ₁)
  let e := nativePantsProjectiveInteriorChart R hg hgenus hA hAlt L hGeom q hq a₀
  obtain ⟨H, h₁, h₂⟩ := exists_nativePantsBoundaryCollar R hg hgenus hA hAlt hGeom L q hq hb a₀
  refine ⟨exponentialCollarHeight m ∘ H, (isEmbedding_exponentialCollarHeight m hm hp).comp
    H.isEmbedding, ?_, ?_⟩
  · intro w
    rw [Function.comp_apply, h₂]
    exact Prod.ext rfl (Subtype.ext (by simp [exponentialCollarHeight]))
  intro x
  dsimp only
  rw [Function.comp_apply, h₁]
  have hx := nativePantsProjectiveInteriorChart_inverse_q_val R hg hgenus hA hAlt L hGeom
    q hq a₀ (e x).1 (e x).2
  rw [Prod.mk.eta, show nativePantsProjectiveInteriorChart R hg hgenus hA hAlt L hGeom q hq a₀ = e
    from rfl, e.symm_apply_apply] at hx
  constructor
  · have hy := projectivize_finiteSpectrumMinSection Finset.univ Finset.univ_nonempty a
      ⟨(e x).1.val, (e x).1.property.2⟩
    apply Eq.symm
    refine Eq.trans ((projectivizeNonnegativeSpectrum_eq_iff _ (σ (e x).1)).mpr
      ⟨(e x).2.val⁻¹, inv_pos.mpr (e x).2.property.1, ?_⟩) hy
    intro b
    exact congrArg (fun v : NonnegativeSpectrum X => (v b : ℝ)) hx
  · change expNegInvGlue ((e x).2.val / m (e x).1) = _
    rw [hx, pantsThreeBlockSum_scale, expNegInvGlue,
      ite_eq_right (div_pos (e x).2.property.1 (hp (e x).1)).not_ge, inv_div, div_eq_inv_mul]

end LowDimensionalTopology.Geometry.Teichmuller
