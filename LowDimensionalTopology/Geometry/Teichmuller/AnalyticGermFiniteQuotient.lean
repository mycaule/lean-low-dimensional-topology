/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Finite generation of ideals by division modulo one of their members. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

open scoped Pointwise

variable {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing R]

theorem finite_quotient_of_division (π : R →+* S) (x f : S) (n : ℕ)
    (h : ∀ g : S, ∃ (q : S) (b : ℕ → R),
      g = f * q + ∑ j ∈ Finset.range n, π (b j) * x ^ j) :
    IsNoetherianRing (S ⧸ Ideal.span {f}) := by
  let I : Ideal S := Ideal.span {f}
  let p := Ideal.Quotient.mk I
  let : Algebra R (S ⧸ I) := (p.comp π).toAlgebra
  let W := (fun j : ℕ => p x ^ j) '' (Finset.range n : Set ℕ)
  have hW : Submodule.span R W = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨q, b, hg⟩ := h g
    have hf : p f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (mem_singleton _))
    change p g ∈ Submodule.span R W
    rw [hg, map_add, map_mul, hf, zero_mul, zero_add, map_sum]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [map_mul, map_pow]
    have hj' : p x ^ j ∈ Submodule.span R W :=
      Submodule.subset_span (mem_image_of_mem _ hj)
    have hm := Submodule.smul_mem (Submodule.span R W) (b j) hj'
    rw [Algebra.smul_def] at hm
    exact hm
  have : Module.Finite R (S ⧸ I) :=
    ⟨Submodule.fg_def.mpr ⟨W, (Finset.finite_toSet _).image _, hW⟩⟩
  exact isNoetherian_of_tower R (inferInstance : IsNoetherian R (S ⧸ I))

theorem ideal_fg_of_division (π : R →+* S) (x f : S) (n : ℕ)
    (h : ∀ g : S, ∃ (q : S) (b : ℕ → R),
      g = f * q + ∑ j ∈ Finset.range n, π (b j) * x ^ j)
    (J : Ideal S) (hf : f ∈ J) : J.FG := by
  let I : Ideal S := Ideal.span {f}
  have hn := finite_quotient_of_division π x f n h
  have hm := (isNoetherianRing_iff_ideal_fg _).mp hn (J.map (Ideal.Quotient.mk I))
  refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective hm ?_ Ideal.Quotient.mk_surjective
  have hk : RingHom.ker (Ideal.Quotient.mk I) = I := by
    ext
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [hk, inf_eq_right.mpr (show I ≤ J from Ideal.span_le.mpr (singleton_subset_iff.mpr hf))]
  exact Submodule.fg_span_singleton _

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
