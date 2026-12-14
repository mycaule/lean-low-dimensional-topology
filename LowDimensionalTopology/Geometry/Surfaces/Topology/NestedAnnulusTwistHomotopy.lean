/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.NestedAnnulusTwistDisplacement

/-! The signed global angular displacement gives a boundary-fixed
homotopy from a nested annulus twist to one signed standard full turn.
The radial coordinate is interpolated inside the same closed interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The actual twist supported in an embedded subannulus with the same
core is homotopic, relative to both outer edges, to one signed full turn. -/
theorem exists_nested_annulus_twist_homotopy
    (k : C(Circle × I, Circle × I)) (hk : Topology.IsClosedEmbedding k)
    (ho : IsOpen (k '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hint : ∀ p, 0 < ((k p).2 : ℝ) ∧ ((k p).2 : ℝ) < 1)
    (a b : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hb : 0 < (b : ℝ) ∧ (b : ℝ) < 1)
    (hcore : range (fun s => k (s, a)) = range (fun s : Circle => (s, b))) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ ∃ H : C(I × (Circle × I), Circle × I),
      (∀ p, H (0, p) = dehnAmbientHomeomorph k hk ho p) ∧
      (∀ p, H (1, p) = (p.1 * Circle.exp ((n : ℝ) * (2 * Real.pi) * (p.2 : ℝ)), p.2)) ∧
      ∀ t s (u : I), u = 0 ∨ u = 1 → H (t, (s, u)) = (s, u) := by
  obtain ⟨n, hn, D, hD, hD0, hD1⟩ :=
    exists_nested_annulus_twist_displacement k hk ho hint a b ha hb hcore
  let F := dehnAmbientHomeomorph k hk ho
  let H : C(I × (Circle × I), Circle × I) :=
    ⟨fun p =>
      (p.2.1 * Circle.exp ((1 - (p.1 : ℝ)) * D p.2 +
        (p.1 : ℝ) * ((n : ℝ) * (2 * Real.pi) * (p.2.2 : ℝ))),
        Icc.convexComb (F p.2).2 p.2.2 p.1), by
      apply Continuous.prodMk
      · fun_prop
      · unfold Icc.convexComb
        fun_prop⟩
  have hedge (s : Circle) (u : I) (hu : u = 0 ∨ u = 1) : F (s, u) = (s, u) := by
    apply dehnAmbientHomeomorph_apply_not_mem
    rintro ⟨p, hp⟩
    have hi := hint p
    rw [hp] at hi
    rcases hu with rfl | rfl
    · exact (lt_irrefl 0) hi.1
    · exact (lt_irrefl 1) hi.2
  refine ⟨n, hn, H, ?_, ?_, ?_⟩
  · intro p
    apply Prod.ext
    · change p.1 * Circle.exp ((1 - (0 : ℝ)) * D p + (0 : ℝ) * _) = (F p).1
      simp only [sub_zero, one_mul, zero_mul, add_zero, hD]
      simp [div_eq_mul_inv, mul_comm, F]
    · exact Icc.convexComb_zero _ _
  · intro p
    apply Prod.ext
    · change p.1 * Circle.exp ((1 - (1 : ℝ)) * D p + (1 : ℝ) * _) = _
      simp only [sub_self, zero_mul, one_mul, zero_add]
    · exact Icc.convexComb_one _ _
  · intro t s u hu
    rcases hu with rfl | rfl
    · change (s * Circle.exp ((1 - (t : ℝ)) * D (s, 0) +
        (t : ℝ) * ((n : ℝ) * (2 * Real.pi) * (0 : ℝ))),
        Icc.convexComb (F (s, 0)).2 0 t) = (s, 0)
      rw [hD0, hedge s 0 (Or.inl rfl)]
      simp only [mul_zero, add_zero, Circle.exp_zero, mul_one, Icc.convexComb_eq]
    · change (s * Circle.exp ((1 - (t : ℝ)) * D (s, 1) +
        (t : ℝ) * ((n : ℝ) * (2 * Real.pi) * (1 : ℝ))),
        Icc.convexComb (F (s, 1)).2 1 t) = (s, 1)
      rw [hD1, hedge s 1 (Or.inr rfl)]
      have he : (1 - (t : ℝ)) * ((n : ℝ) * (2 * Real.pi)) +
          (t : ℝ) * ((n : ℝ) * (2 * Real.pi) * (1 : ℝ)) =
          (n : ℝ) * (2 * Real.pi) := by ring
      rw [he]
      simp only [Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow, mul_one, Icc.convexComb_eq]

/-- A nested annular chart acts on the ambient image of its outer chart
by exactly the same actual identity-extended coordinate twist. -/
theorem dehnAmbientHomeomorph_comp_nested_annulus
    {X : Type} [TopologicalSpace X]
    (A B : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hB : Topology.IsClosedEmbedding B)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (k : C(Circle × I, Circle × I)) (hk : Topology.IsClosedEmbedding k)
    (hko : IsOpen (k '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hcomp : ∀ p, A p = B (k p)) (p : Circle × I) :
    dehnAmbientHomeomorph A hA hAo (B p) = B (dehnAmbientHomeomorph k hk hko p) := by
  by_cases hp : p ∈ range k
  · obtain ⟨⟨s, u⟩, rfl⟩ := hp
    rw [← hcomp, dehnAmbientHomeomorph_apply_image, dehnAmbientHomeomorph_apply_image, hcomp]
  · have hBp : B p ∉ range A := by
      rintro ⟨z, hz⟩
      exact hp ⟨z, hB.injective ((hcomp z).symm.trans hz)⟩
    rw [dehnAmbientHomeomorph_apply_not_mem A hA hAo hBp,
      dehnAmbientHomeomorph_apply_not_mem k hk hko hp]

end LowDimensionalTopology.Geometry.Surfaces
