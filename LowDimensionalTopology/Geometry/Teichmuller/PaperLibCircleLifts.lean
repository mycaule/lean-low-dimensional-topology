/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Circle lifting is adapted from The PaperLib contributors,
PaperLib/Topology/SurfaceMappingClass/HyperbolicCover.lean at
https://github.com/google-deepmind/formal-papers, commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0), to the distinct
standard quotient used by its filling-network intersection theorem.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibAxisCircle

/-! # Original circle classes and fixed full deck elements on the standard surface -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology UpperHalfPlane TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller.PaperLibAxis
open Surfaces

theorem exists_equivariant_circle_lift {g : ℕ} (hg : 2 ≤ g)
    (f : C(Circle, HyperbolicSurface hg)) {z₀ : ℍ}
    (hz₀ : hyperbolicSurfaceProj hg z₀ = f 1) :
    ∃ (c : C(ℝ, ℍ)) (γ : hyperbolicSurfaceGroup hg),
      c 0 = z₀ ∧
      (∀ t : ℝ, hyperbolicSurfaceProj hg (c t) = f (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c (t + 1) = γ • c t) := by
  let fR : C(ℝ, HyperbolicSurface hg) :=
    ⟨fun t ↦ f (Circle.exp (2 * Real.pi * t)),
      f.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))⟩
  have h0 : hyperbolicSurfaceProj hg z₀ = fR 0 := by simp [fR, hz₀]
  obtain ⟨c, ⟨hc0, hcp⟩, _⟩ :=
    (hyperbolicSurfaceProj_isQuotientCoveringMap hg).isCoveringMap.existsUnique_continuousMap_lifts fR 0 z₀ h0
  have h1p : hyperbolicSurfaceProj hg (c 1) = hyperbolicSurfaceProj hg z₀ := by
    have hp1 := congrFun hcp 1
    have hp0 := congrFun hcp 0
    simp only [Function.comp_apply, fR, ContinuousMap.coe_mk, mul_one, mul_zero,
      Circle.exp_two_pi, Circle.exp_zero] at hp1 hp0
    exact hp1.trans (hp0.symm.trans (by rw [hc0]))
  obtain ⟨γ, hγ⟩ := Quotient.eq''.mp h1p
  refine ⟨c, γ, hc0, fun t ↦ congrFun hcp t, fun t ↦ ?_⟩
  let c₁ : ℝ → ℍ := fun s ↦ c (s + 1)
  let c₂ : ℝ → ℍ := fun s ↦ γ • c s
  have hcp' : ∀ s : ℝ, hyperbolicSurfaceProj hg (c s) = fR s := fun s ↦ congrFun hcp s
  have hcomp : hyperbolicSurfaceProj hg ∘ c₁ = hyperbolicSurfaceProj hg ∘ c₂ := by
    ext s; simp only [Function.comp_apply, c₁, c₂, projection_smul, hcp', fR,
      ContinuousMap.coe_mk]
    congr 1; rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have heq := (hyperbolicSurfaceProj_isQuotientCoveringMap hg).isCoveringMap.eq_of_comp_eq
    (c.continuous.comp (continuous_id.add continuous_const))
    ((continuous_const_smul γ).comp c.continuous) hcomp 0 (by simp [hc0, hγ])
  exact congrFun heq t


/-- Essentiality of the actual circle forces its full deck element to be nontrivial. -/
theorem exists_nontrivial_equivariant_circle_lift {g : ℕ} (hg : 2 ≤ g)
    (f : EssentialSimpleCircle (HyperbolicSurface hg)) :
    ∃ (c : C(ℝ, ℍ)) (a : hyperbolicSurfaceGroup hg), a ≠ 1 ∧
      (∀ t : ℝ, hyperbolicSurfaceProj hg (c t) = f.val (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c (t + 1) = a • c t) := by
  obtain ⟨z, hz⟩ := Quotient.mk_surjective (f.val 1)
  obtain ⟨c, a, _, hc, hper⟩ := exists_equivariant_circle_lift hg f.val hz
  refine ⟨c, a, ?_, hc, hper⟩
  intro h1
  have hper' (t : ℝ) : c (t + 1) = c t := by rw [hper, h1, one_smul]
  let d := TopologicalSpace.descendPeriodicCircle c c.continuous hper'
  let p : C(ℍ, HyperbolicSurface hg) :=
    ⟨hyperbolicSurfaceProj hg, (hyperbolicSurfaceProj_isQuotientCoveringMap hg).continuous⟩
  have hpd : p.comp d = f.val := by
    ext u
    obtain ⟨t, rfl⟩ := exists_exp_two_pi u
    change hyperbolicSurfaceProj hg (d (Circle.exp (2 * Real.pi * t))) = _
    rw [TopologicalSpace.descendPeriodicCircle_apply_exp]
    exact hc t
  apply f.property.2
  rw [← hpd]
  exact ((id_nullhomotopic ℍ).comp_left d).comp_right p

/-- A whole circle homotopy retains the same full deck element in its lifted family. -/
theorem lift_homotopy_same_deck {g : ℕ} (hg : 2 ≤ g)
    {f k : C(Circle, HyperbolicSurface hg)} {c : C(ℝ, ℍ)}
    {a : hyperbolicSurfaceGroup hg}
    (hc : ∀ t : ℝ, hyperbolicSurfaceProj hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = a • c t) (h : f.Homotopic k) :
    ∃ d : C(ℝ, ℍ),
      (∀ t : ℝ, hyperbolicSurfaceProj hg (d t) = k (Circle.exp (2 * Real.pi * t))) ∧
      ∀ t : ℝ, d (t + 1) = a • d t := by
  obtain ⟨H⟩ := h
  let hp := (hyperbolicSurfaceProj_isQuotientCoveringMap hg).isCoveringMap
  let K : C(I × ℝ, HyperbolicSurface hg) :=
    ⟨fun s => H (s.1, Circle.exp (2 * Real.pi * s.2)),
      H.continuous.comp (continuous_fst.prodMk
        (Circle.exp.continuous.comp (continuous_const.mul continuous_snd)))⟩
  have hK0 (t : ℝ) : K (0, t) = hyperbolicSurfaceProj hg (c t) :=
    (H.apply_zero _).trans (hc t).symm
  let L := hp.liftHomotopy K c hK0
  have hL0 (t : ℝ) : L (0, t) = c t := hp.liftHomotopy_zero K c hK0 t
  have hLp (s : I) (t : ℝ) : hyperbolicSurfaceProj hg (L (s, t)) =
      H (s, Circle.exp (2 * Real.pi * t)) :=
    congrFun (hp.liftHomotopy_lifts K c hK0) (s, t)
  have hLper (s : I) (t : ℝ) : L (s, t + 1) = a • L (s, t) := by
    have heq := hp.eq_of_comp_eq
      (L.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
      ((continuous_const_smul a).comp L.continuous)
      (show hyperbolicSurfaceProj hg ∘ (fun s : I × ℝ => L (s.1, s.2 + 1)) =
          hyperbolicSurfaceProj hg ∘ (fun s : I × ℝ => a • L s) from by
        ext ⟨u, v⟩
        simp only [Function.comp_apply, projection_smul, hLp]
        congr 2
        rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])
      (0, 0) (by
        change L (0, (0 : ℝ) + 1) = a • L (0, 0)
        rw [hL0, hL0]
        exact hper 0)
    exact congrFun heq (s, t)
  refine ⟨⟨fun t => L (1, t), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun t => ?_, fun t => hLper 1 t⟩
  exact (hLp 1 t).trans (H.apply_one _)

/-- Equality of unoriented original classes allows reversing the representative,
without changing its actual image, to obtain a full oriented homotopy. -/
theorem exists_oriented_representative {X : Type} [TopologicalSpace X]
    (c d : EssentialSimpleCircle X) (h : c.freeClass = d.freeClass) :
    ∃ c' : EssentialSimpleCircle X,
      range c'.val = range c.val ∧ c'.val.Homotopic d.val := by
  rcases (EssentialSimpleCircle.freeClass_eq_iff c d).mp h with hf | hr
  · exact ⟨c, rfl, hf⟩
  · refine ⟨c.reverse, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z⁻¹, rfl⟩
      · rintro ⟨z, rfl⟩
        refine ⟨z⁻¹, ?_⟩
        change c.val (z⁻¹)⁻¹ = c.val z
        rw [inv_inv]
    · have hh := hr.comp (ContinuousMap.Homotopic.refl circleReversal)
      simpa only [EssentialSimpleCircle.reverse, comp_circleReversal_twice] using hh

end LowDimensionalTopology.Geometry.Teichmuller.PaperLibAxis
