/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

The covering-homotopy argument adapts the proof in Google DeepMind's
formal-papers, commit e40841e338ca701766205118b02a9f4339ceef94,
PaperLib/Topology/SurfaceMappingClass/HyperbolicCover.lean. Here the
statement is independent of either of that source's surface models.
See THIRD_PARTY_NOTICES.md.
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.MulAction

/-! A homotopy of full circle traversals preserves their deck elements
up to conjugacy. The proof uses the homotopy lifting property of the
actual covering map and pointwise freeness of its actual deck action. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- A free homotopy of whole circle maps conjugates the actual full deck
transformations, for any covering whose free deck action is transitive
on each fibre. Neither geometric simplicity nor an atlas is assumed. -/
theorem circle_homotopy_deck_conjugacy
    {G E X : Type} [Group G] [TopologicalSpace E] [TopologicalSpace X]
    [MulAction G E] [IsCancelSMul G E] [ContinuousConstSMul G E]
    (p : E → X) (hp : IsCoveringMap p)
    (hdeck : ∀ (A : G) (z : E), p (A • z) = p z)
    (hfiber : ∀ z w : E, p z = p w → ∃ δ : G, δ • w = z)
    {f k : C(Circle, X)} {c d : C(ℝ, E)} {A B : G}
    (hc : ∀ t : ℝ, p (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hd : ∀ t : ℝ, p (d t) = k (Circle.exp (2 * Real.pi * t)))
    (hcper : ∀ t : ℝ, c (t + 1) = A • c t)
    (hdper : ∀ t : ℝ, d (t + 1) = B • d t)
    (h : f.Homotopic k) : ∃ δ : G, A * δ = δ * B := by
  obtain ⟨H⟩ := h
  let K : C(I × ℝ, X) :=
    ⟨fun s => H (s.1, Circle.exp (2 * Real.pi * s.2)),
      H.continuous.comp (continuous_fst.prodMk
        (Circle.exp.continuous.comp (continuous_const.mul continuous_snd)))⟩
  have hK0 (t : ℝ) : K (0, t) = p (c t) := (H.apply_zero _).trans (hc t).symm
  let L := hp.liftHomotopy K c hK0
  have hL0 (t : ℝ) : L (0, t) = c t := hp.liftHomotopy_zero K c hK0 t
  have hLp (s : I) (t : ℝ) : p (L (s, t)) = H (s, Circle.exp (2 * Real.pi * t)) :=
    congrFun (hp.liftHomotopy_lifts K c hK0) (s, t)
  have hLper (s : I) (t : ℝ) : L (s, t + 1) = A • L (s, t) := by
    have heq := hp.eq_of_comp_eq
      (L.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
      ((continuous_const_smul A).comp L.continuous)
      (show p ∘ (fun s : I × ℝ => L (s.1, s.2 + 1)) =
          p ∘ (fun s : I × ℝ => A • L s) from by
        ext ⟨u, v⟩
        simp only [Function.comp_apply, hdeck, hLp]
        congr 2
        rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])
      (0, 0) (by
        change L (0, (0 : ℝ) + 1) = A • L (0, 0)
        rw [hL0, hL0]
        exact hcper 0)
    exact congrFun heq (s, t)
  have hfinal : p (L (1, 0)) = p (d 0) := by rw [hLp, H.apply_one, hd]
  obtain ⟨δ, hδ⟩ := hfiber _ _ hfinal
  have hL1 (t : ℝ) : L (1, t) = δ • d t := by
    have heq := hp.eq_of_comp_eq
      (L.continuous.comp (continuous_const.prodMk continuous_id))
      ((continuous_const_smul δ).comp d.continuous)
      (show p ∘ (fun t : ℝ => L (1, t)) = p ∘ (fun t : ℝ => δ • d t) from by
        ext t
        simp only [Function.comp_apply, hdeck, hLp, H.apply_one, hd])
      0 hδ.symm
    exact congrFun heq t
  refine ⟨δ, IsCancelSMul.right_cancel _ _ (d 0) ?_⟩
  rw [mul_smul, mul_smul, ← hdper 0, ← hL1, ← hL1, hLper]

end LowDimensionalTopology.Geometry.Teichmuller
