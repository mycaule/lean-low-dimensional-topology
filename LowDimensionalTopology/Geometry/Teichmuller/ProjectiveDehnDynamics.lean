/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedClosurePositivePants

/-! Projective dynamics of marked spectra along twist powers with bounded additive errors. -/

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

/-- Dividing by the twist exponent eliminates a bounded additive error,
even at coordinates where the limiting intersection number is zero. -/
theorem tendsto_real_of_bounded_linear_error
    (f : ℕ → ℝ) (m C : ℝ) (h : ∀ k : ℕ, 0 < k → |f k - k * m| ≤ C) :
    Tendsto (fun k : ℕ => f k / k) atTop (𝓝 m) := by
  have hz : Tendsto (fun k : ℕ => C / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) hz (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (h k hk) hpos.le

/-- Simultaneous projective limit in the full product quotient, with the
actual surface action and no choice of finite detecting coordinates. -/
theorem tendsto_projectiveSpectrumHomeomorph_of_bounded_error
    (a : A₀) (f : V₀) (ha : 0 < (f.val a : ℝ)) (E : ℕ → X ≃ₜ X)
    (herr : ∀ b : A₀, ∃ C : ℝ, ∀ k : ℕ, 0 < k →
      |(f.val ((essentialSimpleFreeClassEquiv (E k)).symm b) : ℝ) -
        (k : ℝ) * ((ι a b : ℝ) * (f.val a : ℝ))| ≤ C) :
    Tendsto (fun k => projectiveSpectrumHomeomorph (E k) (π₀ f)) atTop (𝓝 (j₀ a)) := by
  let u (k : ℕ) := nonzeroNonnegativeSpectrumReindex (essentialSimpleFreeClassEquiv (E k)) f
  let c (k : ℕ) : W₀ := ⟨(max (k : ℝ) 1)⁻¹, inv_pos.mpr (lt_max_of_lt_right zero_lt_one)⟩
  let v (k : ℕ) := scaleNonzeroNonnegativeSpectrumPositive (c k) (u k)
  let r : W₀ := ⟨f.val a, ha⟩
  have hv : Tendsto v atTop (𝓝 (weightedIntersectionSpectrum R hg hgenus hGeom (r, a))) := by
    refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr ?_)
    intro b
    apply tendsto_subtype_rng.mpr
    obtain ⟨C, h⟩ := herr b
    change Tendsto _ _ (𝓝 ((f.val a : ℝ) * (ι a b : ℝ)))
    rw [mul_comm]
    refine (tendsto_real_of_bounded_linear_error (fun k => ((u k).val b : ℝ)) _ C h).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    change _ / (k : ℝ) = (max (k : ℝ) 1)⁻¹ * ((u k).val b : ℝ)
    rw [max_eq_left (by exact_mod_cast hk), div_eq_inv_mul]
  rw [← projectivize_weightedIntersectionSpectrum R hg hgenus hGeom r a]
  refine (isQuotientMap_projectivizeNonnegativeSpectrum.continuous.continuousAt.tendsto.comp
    hv).congr' (Eventually.of_forall fun k => ?_)
  exact (projectivizeNonnegativeSpectrum_eq_iff (v k) (u k)).mpr
    ⟨(c k).val, (c k).property, fun _ => rfl⟩

/-- Equivariance holds for the entire intersection closure under any actual
change of marking. No orientation assumption enters the intersection count. -/
theorem projectiveSpectrumHomeomorph_image_originalThurstonBoundary (e : X ≃ₜ X) :
    projectiveSpectrumHomeomorph e '' B₀ = B₀ := by
  let E := essentialSimpleFreeClassEquiv e
  have h (a : A₀) : projectiveSpectrumHomeomorph e (j₀ a) = j₀ (E a) := by
    apply congrArg π₀
    apply Subtype.ext
    funext b
    apply Subtype.ext
    change (ι a (E.symm b) : ℝ) = (ι (E a) b : ℝ)
    have hh := geometricIntersectionNumber_homeomorph R R hg hgenus hgenus hGeom hGeom
      e a (E.symm b)
    change ι (E a) (E (E.symm b)) = _ at hh
    rw [E.apply_symm_apply] at hh
    rw [hh]
  change projectiveSpectrumHomeomorph e '' closure (range j₀) = closure (range j₀)
  rw [Homeomorph.image_closure, ← range_comp]
  congr 1
  rw [show projectiveSpectrumHomeomorph e ∘ j₀ = j₀ ∘ E by funext a; exact h a]
  exact E.surjective.range_comp _

end LowDimensionalTopology.Geometry.Teichmuller
