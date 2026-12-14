/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.NestedAnnulusTwistHomotopy

/-! The boundary-fixed homotopy for a nested annulus extends to the
original ambient space. Its sign records the actual core reparameterization
and the choice of side; no common circle parameter is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Actual ambient full twists agree up to sign when one annular chart
is contained in the open interior of the other and has the same core trace. -/
theorem dehnAmbientHomeomorph_homotopic_or_symm_of_nested
    {X : Type} [TopologicalSpace X]
    (A B : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hB : Topology.IsClosedEmbedding B)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hBo : IsOpen (B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (k : C(Circle × I, Circle × I)) (hk : Topology.IsClosedEmbedding k)
    (hko : IsOpen (k '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hcomp : ∀ p, A p = B (k p))
    (hint : ∀ p, 0 < ((k p).2 : ℝ) ∧ ((k p).2 : ℝ) < 1)
    (a b : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hb : 0 < (b : ℝ) ∧ (b : ℝ) < 1)
    (hcore : range (fun s => k (s, a)) = range (fun s : Circle => (s, b))) :
    ContinuousMap.Homotopic (ContinuousMap.ofClass (dehnAmbientHomeomorph A hA hAo))
      (ContinuousMap.ofClass (dehnAmbientHomeomorph B hB hBo)) ∨
    ContinuousMap.Homotopic (ContinuousMap.ofClass (dehnAmbientHomeomorph A hA hAo))
      (ContinuousMap.ofClass (dehnAmbientHomeomorph B hB hBo).symm) := by
  obtain ⟨n, hn, H, hH0, hH1, hHbd⟩ :=
    exists_nested_annulus_twist_homotopy k hk hko hint a b ha hb hcore
  let K : C(I × (Circle × I), X) := ⟨fun p => B (H p), by fun_prop⟩
  have run (g : C(X, X))
      (hgin : ∀ p : Circle × I, g (B p) =
        B (p.1 * Circle.exp ((n : ℝ) * (2 * Real.pi) * (p.2 : ℝ)), p.2))
      (hgout : ∀ x, x ∉ range B → g x = x) :
      ContinuousMap.Homotopic (ContinuousMap.ofClass (dehnAmbientHomeomorph A hA hAo)) g := by
    apply homotopic_of_closed_annulus_homotopy B hB hBo _ g K
    · intro p
      exact (congrArg B (hH0 p)).trans
        (dehnAmbientHomeomorph_comp_nested_annulus A B hA hB hAo k hk hko hcomp p).symm
    · intro p
      exact (congrArg B (hH1 p)).trans (hgin p).symm
    · intro t s u hu
      exact congrArg B (hHbd t s u hu)
    · intro x hx
      apply dehnAmbientHomeomorph_apply_not_mem
      rintro ⟨p, hp⟩
      exact hx ⟨k p, (hcomp p).symm.trans hp⟩
    · exact hgout
  rcases hn with rfl | rfl
  · left
    apply run
    · rintro ⟨s, u⟩
      simp only [ContinuousMap.coe_ofClass, Int.cast_one, one_mul,
        dehnAmbientHomeomorph_apply_image]
    · exact fun x hx => dehnAmbientHomeomorph_apply_not_mem B hB hBo hx
  · right
    apply run
    · rintro ⟨s, u⟩
      simp only [ContinuousMap.coe_ofClass, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        dehnAmbientHomeomorph_symm_apply_image]
    · intro x hx
      exact (dehnAmbientHomeomorph B hB hBo).symm_apply_eq.mpr
        (dehnAmbientHomeomorph_apply_not_mem B hB hBo hx).symm

/-- Containment in the outer open annulus supplies the actual change of
annular coordinates and all hypotheses of the nested comparison. -/
theorem dehnAmbientHomeomorph_homotopic_or_symm_of_range_subset
    {X : Type} [TopologicalSpace X]
    (A B : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hB : Topology.IsClosedEmbedding B)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hBo : IsOpen (B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hsub : range A ⊆ B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})
    (a b : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hb : 0 < (b : ℝ) ∧ (b : ℝ) < 1)
    (hcore : range (fun s => A (s, a)) = range (fun s => B (s, b))) :
    ContinuousMap.Homotopic (ContinuousMap.ofClass (dehnAmbientHomeomorph A hA hAo))
      (ContinuousMap.ofClass (dehnAmbientHomeomorph B hB hBo)) ∨
    ContinuousMap.Homotopic (ContinuousMap.ofClass (dehnAmbientHomeomorph A hA hAo))
      (ContinuousMap.ofClass (dehnAmbientHomeomorph B hB hBo).symm) := by
  let E := hB.isEmbedding.toHomeomorph
  have hmem (p : Circle × I) : A p ∈ range B := by
    obtain ⟨q, _, hq⟩ := hsub (mem_range_self p)
    exact ⟨q, hq⟩
  let k : C(Circle × I, Circle × I) :=
    ⟨fun p => E.symm ⟨A p, hmem p⟩, by fun_prop⟩
  have hcomp (p : Circle × I) : A p = B (k p) :=
    (congrArg Subtype.val (E.apply_symm_apply ⟨A p, hmem p⟩)).symm
  have hk : Topology.IsClosedEmbedding k := by
    apply k.continuous.isClosedEmbedding
    intro p q hpq
    apply hA.injective
    exact (hcomp p).trans ((congrArg B hpq).trans (hcomp q).symm)
  have hko : IsOpen (k '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) := by
    have heq : k '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} =
        B ⁻¹' (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, hcomp q⟩
      · rintro ⟨q, hq, heq⟩
        exact ⟨q, hq, hB.injective ((hcomp q).symm.trans heq)⟩
    rw [heq]
    exact hAo.preimage hB.continuous
  have hint (p : Circle × I) : 0 < ((k p).2 : ℝ) ∧ ((k p).2 : ℝ) < 1 := by
    obtain ⟨q, hq, heq⟩ := hsub (mem_range_self p)
    have hh : q = k p := hB.injective (heq.trans (hcomp p))
    exact hh ▸ hq
  apply dehnAmbientHomeomorph_homotopic_or_symm_of_nested A B hA hB hAo hBo
    k hk hko hcomp hint a b ha hb
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := hcore ▸ mem_range_self s
    exact ⟨t, hB.injective (ht.trans (hcomp (s, a)))⟩
  · rintro ⟨s, rfl⟩
    have hs : B (s, b) ∈ range (fun s => A (s, a)) := by
      rw [hcore]
      exact mem_range_self s
    obtain ⟨t, ht⟩ := hs
    exact ⟨t, hB.injective ((hcomp (t, a)).symm.trans ht)⟩

end LowDimensionalTopology.Geometry.Surfaces
