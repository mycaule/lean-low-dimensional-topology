/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedWordConjugacy

/-! The same source orientation flag in the joining words preserves the
direct/inverse alternative of the GIVEN simultaneous peripheral comparison. -/

@[expose] public section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller

/-- One pair comparison and the SAME reference orientation flag on both
targets give the exact direct/inverse alternative for the joined main word
and joined neighboring word. No independent deck correction is chosen. -/
theorem joined_peripheral_pair_conjugacy_alternative
    {G : Type*} [Group G] (a b d e s t k l v : G) (reverse : Bool)
    (hsource : k * a * k⁻¹ = if reverse then s⁻¹ else s)
    (htarget : l * d * l⁻¹ = if reverse then t⁻¹ else t)
    (hpair : (v * a * v⁻¹ = d ∧ v * b * v⁻¹ = e) ∨
      (v * a⁻¹ * v⁻¹ = d ∧ v * b⁻¹ * v⁻¹ = e)) :
    let C := l * v * k⁻¹
    (C * s * C⁻¹ = t ∧ C * (k * b * k⁻¹) * C⁻¹ = l * e * l⁻¹) ∨
      (C * s * C⁻¹ = t⁻¹ ∧ C * (k * b * k⁻¹) * C⁻¹ = (l * e * l⁻¹)⁻¹) := by
  let C := l * v * k⁻¹
  have hcalc (x : G) : C * (k * x * k⁻¹) * C⁻¹ = l * (v * x * v⁻¹) * l⁻¹ := by
    dsimp only [C]
    group
  rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    refine ⟨?_, by rw [hcalc, hb]⟩
    have he : C * (k * a * k⁻¹) * C⁻¹ = l * d * l⁻¹ := by rw [hcalc, ha]
    rw [hsource, htarget] at he
    cases reverse
    · exact he
    · have hi := congrArg Inv.inv he
      simpa only [↓reduceIte, mul_inv_rev, inv_inv, mul_assoc, C] using hi
  · right
    have hai : v * a * v⁻¹ = d⁻¹ := by
      have hi := congrArg Inv.inv ha
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using hi
    have hbi : v * b * v⁻¹ = e⁻¹ := by
      have hi := congrArg Inv.inv hb
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using hi
    refine ⟨?_, ?_⟩
    · have he : C * (k * a * k⁻¹) * C⁻¹ = (l * d * l⁻¹)⁻¹ := by
        rw [hcalc, hai]
        group
      rw [hsource, htarget] at he
      cases reverse
      · exact he
      · have hi := congrArg Inv.inv he
        simpa only [↓reduceIte, mul_inv_rev, inv_inv, mul_assoc, C] using hi
    · rw [hcalc, hbi]
      group

/-- The same given joined main-word conjugacy excludes simultaneous
inversion of the pair. Its neighbor word is therefore conjugated directly. -/
theorem joined_peripheral_neighbor_conjugacy_of_main
    {G : Type*} [Group G] (a b d e s t k l v : G) (reverse : Bool)
    (hsource : k * a * k⁻¹ = if reverse then s⁻¹ else s)
    (htarget : l * d * l⁻¹ = if reverse then t⁻¹ else t)
    (hpair : (v * a * v⁻¹ = d ∧ v * b * v⁻¹ = e) ∨
      (v * a⁻¹ * v⁻¹ = d ∧ v * b⁻¹ * v⁻¹ = e))
    (hne : t ≠ t⁻¹)
    (hmain : (l * v * k⁻¹) * s * (l * v * k⁻¹)⁻¹ = t) :
    (l * v * k⁻¹) * (k * b * k⁻¹) * (l * v * k⁻¹)⁻¹ = l * e * l⁻¹ := by
  rcases joined_peripheral_pair_conjugacy_alternative a b d e s t k l v reverse
    hsource htarget hpair with h | h
  · exact h.2
  · exact False.elim (hne (hmain.symm.trans h.1))

/-- A genuinely hyperbolic actual SL period is not its own projective
inverse, so the inverse alternative above is impossible. -/
theorem realSL_hyperbolic_ne_inverse
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (ht : 4 < (Matrix.trace A.val) ^ 2) :
    Hyperbolic.realSLMobius A ≠ (Hyperbolic.realSLMobius A)⁻¹ := by
  intro h
  have hn : Hyperbolic.realSLMobius A ≠ 1 := by
    intro he
    have hz := Hyperbolic.hSL_trace_sq_of_projection_one A he
    linarith only [hz, ht]
  have hpow : (Hyperbolic.realSLMobius A) ^ 2 = 1 := by
    rw [pow_two]
    calc
      _ = Hyperbolic.realSLMobius A * (Hyperbolic.realSLMobius A)⁻¹ :=
        congrArg (fun z => Hyperbolic.realSLMobius A * z) h
      _ = 1 := mul_inv_cancel _
  have ho : orderOf (Hyperbolic.realSLMobius A) = 2 :=
    (orderOf_eq_prime_iff (p := 2)).mpr ⟨hpow, hn⟩
  have hz := (Hyperbolic.realSLMobius_order_two_iff_trace_zero A hn).mp ho
  rw [hz] at ht
  norm_num at ht

end LowDimensionalTopology.Geometry.Teichmuller
