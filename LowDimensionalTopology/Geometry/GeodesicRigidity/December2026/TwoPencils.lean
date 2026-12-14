module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.TwoPencilsProjective
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.TwoPencilsExceptional

/-! # The two-pencil dichotomy, Lemma 6.1 of the December 2026 proof

The exceptional alternative uses infinitely many collinear values, so it also
applies whenever an open source segment maps into a target line.
-/

@[expose] public section
noncomputable section

open Set Matrix

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Envelope Collapse

theorem pencil_dichotomy (N M : Column →ₗ[ℝ] Column) (a b A B : Column)
    (ha : a ≠ 0) (hb : b ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hab : ¬ Proportional a b) (hAB : ¬ Proportional A B)
    (hN : ∀ x, N x = 0 ↔ ∃ t : ℝ, x = t • a)
    (hM : ∀ x, M x = 0 ↔ ∃ t : ℝ, x = t • b)
    (hA' : ∀ x, N x ⬝ᵥ A = 0) (hB' : ∀ x, M x ⬝ᵥ B = 0) :
    PencilDichotomy N M := by
  obtain ⟨F⟩ := pencil_normal_form N M A B hA hB hAB hA' hB'
  have hp : F.p ≠ 0 := form_ne_of_pair_kernel F.p F.q a ha
    (fun x => (F.kernel_left x).trans (hN x))
  have hr : F.r ≠ 0 := form_ne_of_pair_kernel F.r F.s b hb
    (fun x => (F.kernel_right x).trans (hM x))
  by_cases hc : formColumn F.p ⨯₃ formColumn F.r = 0
  · exact Or.inl (projective_of_dependent F hp hr
      (fun _ hn hm => common_kernel hab hN hM hn hm) hc)
  · exact Or.inr (exceptional_of_independent F a b ha hb hN hM hc)

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
