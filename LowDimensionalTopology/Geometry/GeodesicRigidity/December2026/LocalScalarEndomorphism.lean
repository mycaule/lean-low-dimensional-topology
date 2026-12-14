module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Set.Countable
public import Mathlib.Tactic.Ring

/-! # The slopes of the transported multiplications form an endomorphism of ℝ -/

@[expose] public section
noncomputable section

open Set

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

/-- Uniqueness modulo countable-range errors gives the three ring identities.
The existence of the slopes for all real parameters comes from polarization. -/
theorem analytic_scalar_standard (B : ℝ →+ ℝ)
    (hsl : ∀ a : ℝ, ∃! c : ℝ,
      (range ((B.comp (AddMonoidHom.mulLeft a)) - (AddMonoidHom.mulLeft c).comp B)).Countable) :
    ∀ a : ℝ, (range ((B.comp (AddMonoidHom.mulLeft a)) - (AddMonoidHom.mulLeft a).comp B)).Countable := by
  let E (a c x : ℝ) := B (a * x) - c * B x
  change ∀ a : ℝ, ∃! c : ℝ, (range (E a c)).Countable at hsl
  let l (a : ℝ) := (hsl a).choose
  have h (a : ℝ) : (range (E a (l a))).Countable := (hsl a).choose_spec.1
  have uniq (a c : ℝ) (hc : (range (E a c)).Countable) : l a = c :=
    ((hsl a).choose_spec.2 c hc).symm
  let σ : ℝ →+* ℝ := {
    toFun := l
    map_zero' := uniq 0 0 (by simp [E])
    map_one' := uniq 1 1 (by simp [E])
    map_add' := by
      intro a b
      apply uniq
      refine ((h a).image2 (h b) (fun x y => x + y)).mono ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, ?_⟩
      simp only [E, add_mul, map_add]
      ring
    map_mul' := by
      intro a b
      apply uniq
      refine ((h a).image2 (h b) (fun x y => x + l a * y)).mono ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨_, ⟨b * x, rfl⟩, _, ⟨x, rfl⟩, ?_⟩
      simp only [E, mul_assoc]
      ring }
  intro a
  have he : l a = a := Real.ringHom_apply σ a
  change (range (E a a)).Countable
  simpa only [he] using h a

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
