/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.AnnulusCoreSides
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ClosedAnnulusHomotopyExtension

/-! The full twist of an actual embedded subannulus with the same core
has a global real circle displacement in the outer annulus. Its boundary
displacement is one signed full turn, with the sign derived internally. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The actual nested twist has a continuous global angular displacement,
zero on the outer lower edge and one signed full turn on the upper edge. -/
theorem exists_nested_annulus_twist_displacement
    (k : C(Circle × I, Circle × I)) (hk : Topology.IsClosedEmbedding k)
    (ho : IsOpen (k '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hint : ∀ p, 0 < ((k p).2 : ℝ) ∧ ((k p).2 : ℝ) < 1)
    (a b : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hb : 0 < (b : ℝ) ∧ (b : ℝ) < 1)
    (hcore : range (fun s => k (s, a)) = range (fun s : Circle => (s, b))) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ ∃ D : C(Circle × I, ℝ),
      (∀ x, Circle.exp (D x) = (dehnAmbientHomeomorph k hk ho x).1 / x.1) ∧
      (∀ s, D (s, 0) = 0) ∧ ∀ s, D (s, 1) = (n : ℝ) * (2 * Real.pi) := by
  classical
  let f : C(Circle × I, Circle) := ⟨fun p => (k p).1, by fun_prop⟩
  let d : ℤ := (f.comp ⟨fun s : Circle => (s, (1 : I)), by fun_prop⟩).circleDegree
  have hd : d = 1 ∨ d = -1 := annulus_top_circle_degree_eq_one_or_neg_one k hk.injective a b hcore
  obtain ⟨ρ, hρ, hρ0, hρ1⟩ := exists_annulus_rotation_displacement f
  have hsides := annulus_common_core_opposite_sides k hk.injective a b ha hb ho hcore
  have hdata : ∃ (n : ℤ) (r : C(Circle × I, ℝ)), (n = 1 ∨ n = -1) ∧
      (∀ p, Circle.exp (r p) = (k (dehnAnnulusHomeomorph p)).1 / (k p).1) ∧
      ∀ s (u : I), u = 0 ∨ u = 1 →
        r (s, u) = if ((k (s, u)).2 : ℝ) < (b : ℝ) then 0 else (n : ℝ) * (2 * Real.pi) := by
    rcases hsides with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · refine ⟨d, ρ, hd, hρ, ?_⟩
      intro s u hu
      rcases hu with rfl | rfl
      · rw [hρ0, ite_eq_left (hlo (s, 0) (by exact ha.1))]
      · rw [hρ1, ite_eq_right (not_lt_of_ge (hhi (s, 1) (by exact ha.2)).le)]
    · let r : C(Circle × I, ℝ) := ρ - ContinuousMap.const _ ((d : ℝ) * (2 * Real.pi))
      refine ⟨-d, r, ?_, ?_, ?_⟩
      · rcases hd with hd | hd <;> simp [hd]
      · intro p
        change Circle.exp (ρ p - (d : ℝ) * (2 * Real.pi)) = _
        simpa only [Circle.exp_sub, Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow,
          div_one, f, ContinuousMap.coe_mk] using hρ p
      · intro s u hu
        rcases hu with rfl | rfl
        · change ρ (s, 0) - (d : ℝ) * (2 * Real.pi) = _
          rw [hρ0, ite_eq_right (not_lt_of_ge (hlo (s, 0) (by exact ha.1)).le)]
          simp only [Int.cast_neg, neg_mul, zero_sub]
        · change ρ (s, 1) - (d : ℝ) * (2 * Real.pi) = _
          rw [hρ1, ite_eq_left (hhi (s, 1) (by exact ha.2)), sub_self]
  obtain ⟨n, r, hn, hr, hrbd⟩ := hdata
  let W : Set (Circle × I) := k '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}
  let step : Circle × I → ℝ := fun x => if (x.2 : ℝ) < (b : ℝ) then 0 else (n : ℝ) * (2 * Real.pi)
  have hnotcore (x : Circle × I) (hx : x ∈ Wᶜ) : (x.2 : ℝ) ≠ (b : ℝ) := by
    intro he
    have hm : x ∈ range (fun s : Circle => (s, b)) :=
      ⟨x.1, Prod.ext rfl (Subtype.ext he).symm⟩
    rw [← hcore] at hm
    obtain ⟨s, hs⟩ := hm
    exact hx ⟨(s, a), ha, hs⟩
  have hstep : ContinuousOn step Wᶜ := by
    intro x hx
    have hc : Continuous (fun y : Circle × I => (y.2 : ℝ)) := by fun_prop
    by_cases hxb : (x.2 : ℝ) < (b : ℝ)
    · have hnear := hc.continuousAt.eventually (isOpen_Iio.mem_nhds hxb)
      have he : step =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hnear.mono (fun y hy => ite_eq_left hy)
      exact ((continuous_const : Continuous (fun _ : Circle × I => (0 : ℝ))).continuousAt
        |>.congr_of_eventuallyEq he).continuousWithinAt
    · have hbx : (b : ℝ) < (x.2 : ℝ) := by
        have hncore := hnotcore x hx
        exact lt_of_le_of_ne (le_of_not_gt hxb) (Ne.symm hncore)
      have hnear := hc.continuousAt.eventually (isOpen_Ioi.mem_nhds hbx)
      have he : step =ᶠ[𝓝 x] fun _ => (n : ℝ) * (2 * Real.pi) :=
        hnear.mono (fun y hy => ite_eq_right (not_lt_of_ge hy.le))
      exact ((continuous_const : Continuous (fun _ : Circle × I => (n : ℝ) * (2 * Real.pi))).continuousAt
        |>.congr_of_eventuallyEq he).continuousWithinAt
  have hrfix : ∀ p, p ∉ {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} →
      r p = step (k p) := by
    rintro ⟨s, u⟩ hu
    apply hrbd
    by_cases h0 : 0 < (u : ℝ)
    · right
      apply Subtype.ext
      exact le_antisymm u.property.2 (le_of_not_gt (fun h1 => hu ⟨h0, h1⟩))
    · left
      exact Subtype.ext (le_antisymm (le_of_not_gt h0) u.property.1)
  let D : C(Circle × I, ℝ) :=
    ⟨closedEmbeddingValueExtension k hk r step,
      continuous_closedEmbeddingValueExtension k hk _ ho r step hstep hrfix⟩
  have hedge (s : Circle) (u : I) (hu : u = 0 ∨ u = 1) : (s, u) ∉ range k := by
    rintro ⟨p, hp⟩
    have hi := hint p
    rw [hp] at hi
    rcases hu with rfl | rfl
    · exact (lt_irrefl 0) hi.1
    · exact (lt_irrefl 1) hi.2
  refine ⟨n, hn, D, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ range k
    · obtain ⟨⟨s, u⟩, rfl⟩ := hx
      change Circle.exp (closedEmbeddingValueExtension k hk r step (k (s, u))) = _
      rw [closedEmbeddingValueExtension_apply_image, dehnAmbientHomeomorph_apply_image]
      exact hr (s, u)
    · change Circle.exp (closedEmbeddingValueExtension k hk r step x) = _
      rw [closedEmbeddingValueExtension_apply_not_mem k hk r step hx,
        dehnAmbientHomeomorph_apply_not_mem k hk ho hx, div_self']
      dsimp only [step]
      split_ifs <;> simp only [Circle.exp_zero, Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow]
  · intro s
    change closedEmbeddingValueExtension k hk r step (s, 0) = 0
    rw [closedEmbeddingValueExtension_apply_not_mem k hk r step (hedge s 0 (Or.inl rfl))]
    exact ite_eq_left hb.1
  · intro s
    change closedEmbeddingValueExtension k hk r step (s, 1) = _
    rw [closedEmbeddingValueExtension_apply_not_mem k hk r step (hedge s 1 (Or.inr rfl))]
    exact ite_eq_right (not_lt_of_ge hb.2.le)

end LowDimensionalTopology.Geometry.Surfaces
