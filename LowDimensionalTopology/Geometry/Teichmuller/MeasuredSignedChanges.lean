/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredTransverseChordLaw

/-! On a product coordinate neighborhood all changes have one fixed sign in each direction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F : SingularMeasuredFoliation R}


omit [TopologicalSpace X] in
theorem signed_on {U : Set X} {p : X} (hp : p ∈ U) {u v : X → ℝ}
    (h : ∀ x ∈ U, ∀ y ∈ U, |v x - v y| = |u x - u y|) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ U, v x - v p = s * (u x - u p) := by
  have h' (x) (hx : x ∈ U) (y) (hy : y ∈ U) :=
    abs_eq_abs.mp (h x hx y hy)
  by_cases he : ∀ x ∈ U, v x - v p = u x - u p
  · exact ⟨1, Or.inl rfl, by simpa only [one_mul]⟩
  push Not at he
  obtain ⟨x, hx, hn⟩ := he
  have ha := (h' x hx p hp).resolve_left hn
  refine ⟨-1, Or.inr rfl, ?_⟩
  intro y hy
  rw [neg_one_mul]
  rcases h' y hy p hp with h₁ | h₁
  · rcases h' y hy x hx with h₂ | h₂
    · exfalso
      apply hn
      linarith
    · linarith
  · exact h₁

variable {G : SingularMeasuredFoliation R} {p : X} {U V : Set X}
    {e d : OpenPartialHomeomorph X ℂ} {f : X ≃ₜ X} {a b : ℝ}

theorem signed_coordinate (hf : IsMeasuredFoliationHomothety F f a)
    (L : ℂ →L[ℝ] ℝ) (hp : p ∈ e.source)
    (hu : Calibrated F (fun x => L (e x)) U)
    (hv : Calibrated F (fun x => L (d x)) V)
    (hU : U ∈ 𝓝 p) (hV : V ∈ 𝓝 (f p)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ x in 𝓝 p,
      L (d (f x) - d (f p)) = s * a * L (e x - e p) := by
  obtain ⟨W, hW, hs, hk⟩ := local_fibers hf hu.1 hv.1 hU hV
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (e.image_mem_nhds hp (inter_mem hW (e.open_source.mem_nhds hp)))
  let B := ball (e p) r
  let T := e.source ∩ (e ⁻¹' B)
  have hT : T ∈ 𝓝 p := inter_mem (e.open_source.mem_nhds hp)
    ((e.continuousAt hp).preimage_mem_nhds (ball_mem_nhds _ hr))
  have hb' (w) (hw : w ∈ B) : w ∈ e.target ∧ e.symm w ∈ W := by
    obtain ⟨x, hx, heq⟩ := hb hw
    subst w
    exact ⟨e.map_source hx.2, by rw [e.left_inv hx.2]; exact hx.1⟩
  have hsub : T ⊆ W := fun x hx => (e.left_inv hx.1) ▸ (hb' (e x) hx.2).2
  have hch (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      |L (d (f x)) - L (d (f y))| = |a * L (e x) - a * L (e y)| := by
    by_cases he : L (e x) = L (e y)
    · rw [he, (hk x (hsub hx) y (hsub hy)).mp he, sub_self, sub_self]
    let j : unitInterval → ℂ := fun t =>
      (1 - (t : ℝ)) • e y + (t : ℝ) • e x
    have hj (t : unitInterval) : j t ∈ B := convex_ball _ _ hy.2 hx.2
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
    let c := e.symm ∘ j
    have hc (t : unitInterval) : L (e (c t)) = (1 - (t : ℝ)) * L (e y) + (t : ℝ) * L (e x) := by
      simp only [c, Function.comp_apply, e.right_inv (hb' _ (hj t)).1]
      simp only [j, map_add, map_smul, smul_eq_mul]
    have hi : Function.Injective ((fun z => L (e z)) ∘ c) := by
      intro s t hst
      simp only [Function.comp_apply, hc] at hst
      exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr he) (by linarith :
        (s : ℝ) * (L (e x) - L (e y)) = (t : ℝ) * (L (e x) - L (e y))))
    have hch := chord_law hf hu hv hs hk c
      (e.continuousOn_symm.comp_continuous (show Continuous j by unfold j; fun_prop)
        fun t => (hb' _ (hj t)).1) (fun t => (hb' _ (hj t)).2) hi
    rw [← mul_sub, abs_mul, abs_of_pos hf.1]
    simpa [c, j, e.left_inv hx.1, e.left_inv hy.1] using hch
  obtain ⟨s, hs', hs₁⟩ := signed_on (u := fun x => a * L (e x))
    (v := fun x => L (d (f x))) (mem_of_mem_nhds hT) hch
  refine ⟨s, hs', ?_⟩
  filter_upwards [hT] with x hx
  rw [map_sub, map_sub, hs₁ x hx]
  ring


theorem signed_change (hf : IsMeasuredFoliationHomothety F f a)
    (hg : IsMeasuredFoliationHomothety G f b)
    (he : ReadsPair F G p e) (hd : ReadsPair F G (f p) d) :
    SignedChange p e d f a b := by
  obtain ⟨he, _, hU, h₁, h₂⟩ := he
  obtain ⟨_, _, hV, h₃, h₄⟩ := hd
  obtain ⟨s, hs, h₅⟩ := signed_coordinate hf Complex.reCLM he h₁ h₃ hU hV
  obtain ⟨t, ht, h₆⟩ := signed_coordinate hg Complex.imCLM he h₂ h₄ hU hV
  exact ⟨s, t, hs, ht, h₅.and h₆⟩

theorem measuredChanges (hf : IsMeasuredFoliationHomothety F f a)
    (hg : IsMeasuredFoliationHomothety G f b) : MeasuredChanges F G f a b :=
  ⟨fun _ _ _ he hd => signed_change (trivial_homothety F) (trivial_homothety G) he hd,
    fun _ _ _ he hd => signed_change hf hg he hd⟩

end LowDimensionalTopology.Geometry.Teichmuller.Measured
