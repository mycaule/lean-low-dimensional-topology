/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsSimultaneousPeriod

/-! Integral changes of all twist parameters act by actual homeomorphisms of the reference surface. -/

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


/-- A whole vector of integer twists has one geometric reindexing,
independent of the marked lengths on which it acts. -/
theorem givenPants_integral_homeomorphic_shift
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (L : L₁)
    (htrace : ∀ j, range (D.cuff j).curve = range (L j).val)
    (Θ : C(nativeFrickeImage hA, J₀ → ℝ)) (H : D₀ ≃ₜ P₁)
    (hlen : ∀ x j, ((H x).1 j : ℝ) = (x.val (L j).freeClass : ℝ))
    (htw : ∀ x j, (H x).2 j = (x.val (L j).freeClass : ℝ) / (2 * Real.pi) * Θ ((Y₀).symm x) j)
    (hphase : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D' : OriginalFNRealization N inc)
      (_transport : OriginalFNMarkedTransport D m D') (j : J₀),
      Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D'.phase j)
    (k : J₀ → ℤ) :
    ∃ f : X ≃ₜ X, ∀ (x : P₁) (b : A₀), (H.symm (shiftPants k x)).val b =
      (H.symm x).val (essentialSimpleFreeClassEquiv f b) := by
  let S : AddSubgroup (J₀ → ℤ) := {
    carrier := {v | ∃ f : X ≃ₜ X, ∀ (x : P₁) (b : A₀),
      (H.symm (integerLengthTwistShift v x)).val b = (H.symm x).val (essentialSimpleFreeClassEquiv f b)}
    zero_mem' := by
      refine ⟨Homeomorph.refl _,fun x b => ?_⟩
      rw [integerLengthTwistShift_zero,essentialSimpleFreeClassEquiv_refl_apply]
    add_mem' := by
      rintro v w ⟨f,hf⟩ ⟨g,hg⟩
      refine ⟨f.trans g,fun x b => ?_⟩
      rw [integerLengthTwistShift_add,hf,hg,essentialSimpleFreeClassEquiv_trans_apply]
    neg_mem' := by
      rintro v ⟨f,hf⟩
      refine ⟨f.symm,fun x b => ?_⟩
      have h := hf (integerLengthTwistShift (-v) x) ((essentialSimpleFreeClassEquiv f).symm b)
      rw [← integerLengthTwistShift_add,add_neg_cancel,integerLengthTwistShift_zero,
        Equiv.apply_symm_apply] at h
      exact h.symm }
  have hu (j : J₀) : Pi.single j 1 ∈ S := by
    obtain ⟨f,ε,hε,h⟩ := givenPants_signed_integral_spectral_shift R hg hgenus hA hAlt
      D L htrace Θ H hlen htw hphase j
    rcases hε with rfl | rfl
    · refine ⟨f.toHomeomorph,fun x b => ?_⟩
      simpa only [integerLengthTwistShift_single,Int.cast_one] using h x.1 x.2 b
    · have hn : Pi.single j (-1) ∈ S := by
        refine ⟨f.toHomeomorph,fun x b => ?_⟩
        simpa only [integerLengthTwistShift_single,Int.cast_neg,Int.cast_one] using h x.1 x.2 b
      simpa only [← Pi.single_neg,neg_neg] using S.neg_mem hn
  have hall : k ∈ S := by
    have he : (∑ j : J₀, k j • (Pi.single j 1 : J₀ → ℤ)) = k := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← he]
    exact S.sum_mem fun i _ => S.zsmul_mem (hu i) _
  exact hall

end LowDimensionalTopology.Geometry.Teichmuller
