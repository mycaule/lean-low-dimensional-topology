/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCorrectedPantsCharts
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawChartOverlap
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawRegionIsometry
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularHalfCollarConformal

/-! Unfold a single cuff at every lift. The actual half-collar correction
in the covering plane is independent of the strip representative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)


open Filter
variable {X : Type} [TopologicalSpace X] (p : ℍ → X) (s : ℝ)
local notation "S" => hCanonicalRegion (hLogDilationSL s)

theorem angular_strip_open : IsOpen S := by
  rw [hCanonicalRegion_logDilation]
  exact isOpen_lt ((continuous_const.mul UpperHalfPlane.continuous_re).abs) UpperHalfPlane.continuous_im

theorem angular_strip_radial (r : ℝ) (z : ℍ) :
    hLogDilationSL r • z ∈ S ↔ z ∈ S := by
  have he : hLogDilationSL r • z =
      (⟨Real.exp (2 * r), Real.exp_pos _⟩ : {a : ℝ // 0 < a}) • z := by
    apply UpperHalfPlane.ext
    rw [hLogDilationSL_coe, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  rw [he, positive_radial_mem_canonical_strip_iff]

theorem angular_transition_strip (t : ℝ) (c : Fin 2) (z : ℍ) :
    angularBookChartTransition t 0 c • z ∈ S ↔ z ∈ S := by
  unfold angularBookChartTransition
  split
  · have he : verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • z = hLogDilationSL (-t/2) • z := by
      apply UpperHalfPlane.ext
      rw [hLogDilationSL_coe, verticalDilationSL_coe, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [he, angular_strip_radial]
  · rw [one_smul]

theorem angular_transition_comm (t r : ℝ) (c : Fin 2) (z : ℍ) :
    angularBookChartTransition t 0 c • (hLogDilationSL r • z) =
      hLogDilationSL r • (angularBookChartTransition t 0 c • z) := by
  unfold angularBookChartTransition
  split
  · apply UpperHalfPlane.ext
    rw [verticalDilationSL_coe, hLogDilationSL_coe, hLogDilationSL_coe, verticalDilationSL_coe,
      mul_left_comm]
  · rw [one_smul, one_smul]

def stripSide (z : ℍ) : Fin 2 := if z.re < 0 then 0 else 1

theorem stripSide_logDilation (r : ℝ) (z : ℍ) :
    stripSide (hLogDilationSL r • z) = stripSide z := by
  have he : (hLogDilationSL r • z).re = Real.exp (2 * r) * z.re := by
    rw [← UpperHalfPlane.coe_re, hLogDilationSL_coe]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      UpperHalfPlane.coe_re]
  have hn : Real.exp (2 * r) * z.re < 0 ↔ z.re < 0 :=
    by simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (Real.exp_pos (2*r)) (b := z.re) (c := 0))
  simp only [stripSide, he, hn]

variable (hl : IsLocalHomeomorph p)
    (hf : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (hLogDilationSL s), p z = p w ↔ ∃ n : ℤ, w = hLogDilationSL (n * s) • z)

include hl hf in
/-- Coincident strips have the same transition on the entire plane. -/
theorem angular_strip_lift_change (B D : Deck)
    (hB : ∀ w : ℍ, p (B • w) = p w) (hD : ∀ w : ℍ, p (D • w) = p w)
    {u v : ℍ} (hu : u ∈ S) (hv : v ∈ S) (h : B • u = D • v) :
    ∃ n : ℤ, v = hLogDilationSL (n * s) • u ∧
      ∀ w : ℍ, B • w = D • (hLogDilationSL (n * s) • w) := by
  obtain ⟨n, hn⟩ :=
    (hf u hu v hv).mp ((hB u).symm.trans ((congrArg p h).trans (hD v)))
  let K := hLogDilationSL (n * s)
  refine ⟨n, hn, ?_⟩
  have hg : (fun w : ℍ => B • w) =ᶠ[𝓝 u] fun w : ℍ => (D * K) • w := by
    apply local_lifts_eventuallyEq_of_comp hl _ _ u (continuous_const_smul B).continuousAt
      (continuous_const_smul _).continuousAt
    · filter_upwards [(angular_strip_open s).mem_nhds hu] with w hw
      simp only [Function.comp_apply, mul_smul, hB, hD]
      exact (hf w hw _ ((angular_strip_radial s _ w).mpr hw)).mpr ⟨n, rfl⟩
    · rw [h, hn, mul_smul]
  have he := realSL_eqOn_of_germs isPreconnected_univ (fun w : ℍ => (D * K) • w)
    (fun _ _ => ⟨D * K, EventuallyEq.rfl⟩) (mem_univ u) B hg
  intro w
  exact (he (mem_univ w)).trans (mul_smul D K w)

variable (hs : 0 < s) (t : ℝ)

/-- Apply the appropriate half-collar correction at every translated
strip. Values on the cut itself follow the right side convention. -/
def unfoldedAngularCorrection (z : ℍ) : ℍ := by
  classical
  exact if h : ∃ B : Deck, (∀ w : ℍ, p (B • w) = p w) ∧ B⁻¹ • z ∈ S then
    h.choose • bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0
      (stripSide (h.choose⁻¹ • z)) (h.choose⁻¹ • z)
    else z

include hl hf in
theorem unfoldedAngularCorrection_strip (B : Deck) (hB : ∀ w : ℍ, p (B • w) = p w)
    (z : ℍ) (hz : z ∈ S) :
    unfoldedAngularCorrection p s hs t (B • z) =
      B • bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 (stripSide z) z := by
  unfold unfoldedAngularCorrection
  split
  next h =>
    let D := h.choose
    have hu : D⁻¹ • (B • z) ∈ S := h.choose_spec.2
    obtain ⟨n, hn, he⟩ := angular_strip_lift_change p s hl hf B D hB h.choose_spec.1 hz hu
      (smul_inv_smul D _).symm
    change D • bookAngularHalfCollarCorrection _ _ _ (stripSide (D⁻¹ • (B • z)))
      (D⁻¹ • (B • z)) = _
    rw [hn, stripSide_logDilation, bookAngularHalfCorrection_eq_raw_parameter,
      bookAngularHalfCorrection_eq_raw_parameter, angular_transition_comm, elementaryMap_logDilation_comm,
      ← he]
  next h => exact False.elim (h ⟨B, hB, by rwa [inv_smul_smul]⟩)

omit [TopologicalSpace X] in
theorem unfoldedAngularCorrection_exterior (z : ℍ) (hz : p z ∉ p '' closedCanonicalSlopeBand s) :
    unfoldedAngularCorrection p s hs t z = z := by
  unfold unfoldedAngularCorrection
  split
  next h =>
    let D := h.choose
    let w := D⁻¹ • z
    have he : D • w = z := smul_inv_smul D z
    have hw : w ∉ closedCanonicalSlopeBand s := fun hw =>
      hz ⟨w, hw, (h.choose_spec.1 w).symm.trans (congrArg p he)⟩
    have hside : if stripSide w = 0 then w.re ≤ 0 else 0 ≤ w.re := by
      unfold stripSide
      split
      next hn => simpa only [ite_true] using hn.le
      next hn =>
        rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
        exact not_lt.mp hn
    exact (congrArg (D • ·) (bookAngularHalfCollarCorrection_eq_self_off_support s hs t
      (stripSide w) w hside hw)).trans he
  next => rfl

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
