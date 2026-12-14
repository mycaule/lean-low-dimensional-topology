module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalChordCoveringCrossing
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalChordIdealEndpoints
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparationCore
public import LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalBetaExpansion
public import LowDimensionalTopology.Statements.Teichmuller.CanonicalLastPairAxisAlternation

/-!
# Alternation of the actual final canonical axes

The two original midpoint chords lift to injective lines with one crossing.
Their native ideal endpoints are therefore separated by zero and infinity.
The fixed-point equation of the actual alpha matrix then gives its positive
off-diagonal product. Availability of the supplied normalized model is separate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation Surfaces.HandleChord Hyperbolic Mobius CanonicalAxisSeparation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

private theorem finite_real_fixed_polynomial (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (x : ℝ)
    (hx : (realSLMobius A).val ((x : ℂ) : ExtendedComplex) = ((x : ℂ) : ExtendedComplex)) :
    A 1 0 * (x * x) + (A 1 1 - A 0 0) * x - A 0 1 = 0 := by
  have hp := (Mobius.Classification.fractionalLinear_fixed_coe_iff
    (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map Complex.ofRealHom A)) (x : ℂ)).mp
      (show Mobius.fractionalLinear _ ((x : ℂ) : ExtendedComplex) = ((x : ℂ) : ExtendedComplex) by
        simpa only [realSLMobius, MonoidHom.comp_apply,
          Mobius.invariantDisc_specialLinear_action] using hx)
  change (A 1 0 : ℂ) * ((x : ℂ) * (x : ℂ)) +
    ((A 1 1 : ℂ) - (A 0 0 : ℂ)) * (x : ℂ) + -(A 0 1 : ℂ) = 0 at hp
  exact_mod_cast hp

/-- The actual final alpha matrix of a supplied normalized canonical model
has positive off-diagonal product, for either determinant-one sign. -/
theorem last_alpha_offDiagonal_pos (P : NormalizedCanonicalFuchsianModel hg e m) :
    0 < P.matrices (finalHandle hg, 0) 0 1 * P.matrices (finalHandle hg, 0) 1 0 := by
  let A := P.matrices (finalHandle hg, (0 : Fin 2))
  let B := P.matrices (finalHandle hg, (1 : Fin 2))
  have hD := P.final_beta_diagonal_expanding
  have hbc := m.surface.markedPolygon_matrices_bc_ne_zero hg P.model
    (m.marking.toHomeomorph.symm.trans e) P.liftBase P.liftBase_proj
    P.matrices P.represents hD.1 hD.2.1 (finalHandle hg, (0 : Fin 2)) (by simp)
  have hb0 : A 0 1 ≠ 0 := (mul_ne_zero_iff.mp hbc).1
  have hc0 : A 1 0 ≠ 0 := (mul_ne_zero_iff.mp hbc).2
  obtain ⟨a, b, ha0, hb0', hpa, hpb, ha, hb⟩ := P.exists_last_chord_lifts
  have h0 : a 0 = b 0 := ha0.trans hb0'.symm
  obtain ⟨hai, _hbi, hmeet⟩ := P.last_chord_lifts_injective_meet a b h0 hpa hpb ha hb
  obtain ⟨N, Wp, Wm, hNo, haN, hWpo, hWmo, hWpc, hWmc, hdis, hNeq, hbpW, hbmW⟩ :=
    P.last_chord_lifts_cross a b h0 hpa hpb
  obtain ⟨r, hr, hrboundary, hap, ham, hbp, hbm⟩ := P.last_chord_lifts_ideal_endpoints a b ha hb
  have hrinf : r ≠ ∞ := by
    intro he
    apply hc0
    apply (realSLMobius_fixed_infty_iff A).mp
    simpa only [he] using hr.2.2.1
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hrinf
  have hzreal : z.im = 0 := (coe_mem_halfPlaneIdealBoundary z).mp hrboundary
  let x : ℝ := z.re
  have hzx : z = (x : ℂ) := Complex.ext rfl (by simpa using hzreal)
  rw [hzx] at hr hbm
  have hfix1 : (realSLMobius A).val ((1 : ℂ) : ExtendedComplex) = ((1 : ℂ) : ExtendedComplex) :=
    hr.2.1
  have hfixx : (realSLMobius A).val ((x : ℂ) : ExtendedComplex) = ((x : ℂ) : ExtendedComplex) :=
    hr.2.2.1
  have hpoly1 := finite_real_fixed_polynomial A 1 hfix1
  have hpolyx := finite_real_fixed_polynomial A x hfixx
  have hx1 : x ≠ 1 := by
    intro he
    apply hr.1
    simp only [he, Complex.ofReal_one]
  have hfactor : (x - 1) * (A 1 0 * x + A 0 1) = 0 := by
    linear_combination hpolyx - x * hpoly1
  have hroot : A 1 0 * x + A 0 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hx1)
  have hx0 : x ≠ 0 := by
    intro he
    apply hb0
    simpa only [he, mul_zero, zero_add] using hroot
  have harange : range (fun t : ℝ => a (-t)) = range a := by
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by simp⟩
  have hcross : ∃ N Wp Wm : Set ℍ, IsOpen N ∧ a (-0) ∈ N ∧ IsOpen Wp ∧ IsOpen Wm ∧
      IsConnected Wp ∧ IsConnected Wm ∧ Disjoint Wp Wm ∧
      N \ range (fun t : ℝ => a (-t)) = Wp ∪ Wm ∧
      (∃ ε > 0, ∀ s, 0 < s → s < ε → b s ∈ Wp) ∧
      (∃ ε > 0, ∀ s, -ε < s → s < 0 → b s ∈ Wm) := by
    exact ⟨N, Wp, Wm, hNo, by simpa using haN, hWpo, hWmo, hWpc, hWmc,
      hdis, by simpa only [harange] using hNeq, hbpW, hbmW⟩
  have hsep := normalized_endpoints_separate
    (a.continuous.comp continuous_neg) b.continuous
    (hai.comp neg_injective)
    (by simpa only [Function.comp_def] using ham.comp tendsto_neg_atTop_atBot)
    (by simpa only [Function.comp_def] using hap.comp tendsto_neg_atBot_atTop)
    hbp hbm
    (fun s t hst => by
      obtain ⟨hs, ht⟩ := hmeet (-s) t hst
      exact ⟨neg_eq_zero.mp hs, ht⟩) hcross
  obtain ⟨k, hk, hscale⟩ := realSLMobius_zero_infty_dilation B
    P.beta_attracting_repelling.2.2.1 P.beta_attracting_repelling.2.1
  have hBreal (y : ℝ) : (realSLMobius B).val ((y : ℂ) : ExtendedComplex) =
      (((k * y : ℝ) : ℂ) : ExtendedComplex) := by
    rw [hscale, mobiusScaling_coe]
    congr 1
    exact (Complex.ofReal_mul k y).symm
  have hxneg : x < 0 := by
    by_contra hn
    have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hx0)
    let C : Set ExtendedComplex := (fun y : ℝ => ((y : ℂ) : ExtendedComplex)) ''
      Icc (min k (k * x)) (max k (k * x))
    have hCboundary : C ⊆ halfPlaneIdealBoundary := by
      rintro w ⟨y, _hy, rfl⟩
      exact (coe_mem_halfPlaneIdealBoundary (y : ℂ)).mpr (by simp)
    have hCc : IsConnected C := (isConnected_Icc (min_le_max : min k (k * x) ≤ max k (k * x))).image _
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    have hpC : (realSLMobius B).val ((1 : ℂ) : ExtendedComplex) ∈ C := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, hBreal, mul_one]
      exact ⟨k, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
    have hmC : (realSLMobius B).val ((x : ℂ) : ExtendedComplex) ∈ C := by
      rw [hBreal]
      exact ⟨k * x, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
    rcases hsep C hCboundary hCc hpC hmC with hI | hZ
    · obtain ⟨y, _hy, he⟩ := hI
      exact OnePoint.coe_ne_infty _ he
    · obtain ⟨y, hy, he⟩ := hZ
      have hypos : 0 < y := lt_of_lt_of_le (lt_min hk (mul_pos hk hxpos)) hy.1
      have hyzero : y = 0 := Complex.ofReal_eq_zero.mp (OnePoint.coe_injective he)
      exact (ne_of_gt hypos) hyzero
  have hproduct : A 0 1 * A 1 0 = (A 1 0) ^ 2 * (-x) := by
    linear_combination A 1 0 * hroot
  change 0 < A 0 1 * A 1 0
  rw [hproduct]
  exact mul_pos (sq_pos_of_ne_zero hc0) (neg_pos.mpr hxneg)

/-- The full original final-pair alternation obligation follows for the supplied
actual normalized model, without assuming availability of such a model. -/
theorem canonicalLastPairAxisAlternation (P : NormalizedCanonicalFuchsianModel hg e m) :
    LowDimensionalTopology.Unproved.Teichmuller.CanonicalLastPairAxisAlternation P :=
  P.last_alpha_offDiagonal_pos

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
