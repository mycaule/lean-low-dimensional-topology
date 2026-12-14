/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ScaledPantsParameterCompactness
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeDominatingRay
public import LowDimensionalTopology.Geometry.Teichmuller.PantsIntegralHomeomorphicShift
public import LowDimensionalTopology.Geometry.Teichmuller.PantsZeroCuffRemainderClosure

/-! Every added spectrum has a lower comparison in each fixed closed pants chart, with identical cuff values. -/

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

/-- A countable realizing sequence in the original spectrum space, with
the scale fixed in advance. No class is dropped from the convergence. -/
theorem exists_fricke_remainder_realizing_sequence (a₀ : A₀) (f : V₀)
    (hf : π₀ f ∈ K₀ a₀) :
    ∃ d : ℕ → D₀, ∀ b, Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * ((d n).val b : ℝ))
      atTop (𝓝 (f.val b : ℝ)) := by
  let := nativeFrickeTopology hA
  obtain ⟨t,C,ht⟩ := exists_fricke_dominating_ray R hg hgenus hA hAlt a₀ f hf
  let r (n : ℕ) : W₀ := ⟨(n : ℝ)+1,show (0 : ℝ) < _ by positivity⟩
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z.val)] with n hn
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  let d := fun n => Y₀ (nativeFrickeHomeomorph hA hAlt (t (r n)))
  have hd (n) (b : A₀) : ((d n).val b : ℝ) = (ℓ (t (r n)) b : ℝ) := by
    change (ℓ ((nativeFrickeHomeomorph hA hAlt).symm
      (nativeFrickeHomeomorph hA hAlt (t (r n)))) b : ℝ) = _
    rw [Homeomorph.symm_apply_apply]
  refine ⟨d,fun b => ?_⟩
  have hu : Tendsto (fun n : ℕ => (f.val b : ℝ) + 1 / (↑n + 1) * C b) atTop (𝓝 (f.val b : ℝ)) := by
    simpa only [zero_mul,add_zero] using ((tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).mul_const (C b)).const_add (f.val b : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hr.eventually ht] with n h
    rw [hd,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact (h b).1
  · filter_upwards [hr.eventually ht] with n h
    rw [hd]
    apply (mul_le_mul_of_nonneg_left (h b).2 (by positivity : (0 : ℝ) ≤ 1 / (↑n + 1))).trans
    change 1 / ((n : ℝ)+1) * (((n : ℝ)+1) * _ + _) ≤ _
    rw [mul_add,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]

/-- The estimate holds even on charts whose chosen lengths vanish.
In those charts equality at other classes has not been used. -/
theorem PantsSublinearEstimate.exists_subordinate_cost
    {J : Type} [Fintype J] {a : J → A₀}
    {H : D₀ ≃ₜ ((J → Ioi (0 : ℝ)) × (J → ℝ))}
    (Q : PantsSublinearEstimate _ a H) (a₀ : A₀) (f : V₀) (hf : π₀ f ∈ K₀ a₀) :
    ∃ v : J → ℝ, Q.spectrum ((fun j => (f.val (a j) : ℝ)),v) ≤ f.val := by
  obtain ⟨d,hd⟩ := exists_fricke_remainder_realizing_sequence R hg hgenus hA hAlt a₀ f hf
  obtain ⟨F,hF⟩ := compact_sublevels_of_native_length_image R hg hgenus hA hAlt
  let r (n : ℕ) : W₀ := ⟨1 / ((n : ℝ)+1),show (0 : ℝ) < _ by positivity⟩
  obtain ⟨_,v,_,_,hle⟩ := Q.scaled_parameters_subsequence F hF (fun n => H (d n)) r f.val (by
    intro b
    simpa only [Homeomorph.symm_apply_apply] using hd b)
  exact ⟨v,hle⟩

end LowDimensionalTopology.Geometry.Teichmuller
