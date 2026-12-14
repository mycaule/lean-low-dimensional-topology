/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPeripheralComparisonUniqueness
public import Mathlib.GroupTheory.GroupAction.Basic

/-! Two genuine stabilizer generators determine every stabilizer word.
Consequently a given peripheral comparison descends to ALL deck translates
of its actual chamber, independently of the representative and with its
true full-group equivariance law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Pointwise
namespace LowDimensionalTopology.Geometry.Teichmuller

/-- A simultaneous comparison of a genuine free basis intertwines EVERY
word in the same actual stabilizer. -/
theorem peripheral_basis_conjugacy_all
    {G H : Type*} [Group G] [Group H] (K : Subgroup G)
    (b : FreeGroupBasis (Fin 2) K) (σ τ : G →* H) (C : H)
    (hpair : ∀ i, C * σ (b i).val * C⁻¹ = τ (b i).val) :
    ∀ a : K, C * σ a.val * C⁻¹ = τ a.val := by
  let f : K →* H :=
    { toFun := fun a => C * σ a.val * C⁻¹
      map_one' := by simp
      map_mul' := by
        intro a d
        simp only [Subgroup.coe_mul, map_mul]
        group }
  have he : f = τ.comp K.subtype := b.ext_hom f (τ.comp K.subtype) hpair
  intro a
  exact DFunLike.congr_fun he a

/-- Representatives differing by the SAME actual stabilizer produce
exactly the same transported comparison. -/
theorem peripheral_orbit_comparison_eq_of_stabilizer
    {G H : Type*} [Group G] [Group H] (K : Subgroup G)
    (b : FreeGroupBasis (Fin 2) K) (σ τ : G →* H) (C : H)
    (hpair : ∀ i, C * σ (b i).val * C⁻¹ = τ (b i).val)
    (γ δ : G) (hmem : δ⁻¹ * γ ∈ K) :
    τ γ * C * (σ γ)⁻¹ = τ δ * C * (σ δ)⁻¹ := by
  let a : K := ⟨δ⁻¹ * γ, hmem⟩
  have ha := peripheral_basis_conjugacy_all K b σ τ C hpair a
  have he : τ a.val * C * (σ a.val)⁻¹ = C := by
    rw [← ha]
    group
  have hg : γ = δ * a.val := by dsimp only [a]; group
  calc
    τ γ * C * (σ γ)⁻¹ = τ δ * (τ a.val * C * (σ a.val)⁻¹) * (σ δ)⁻¹ := by
      rw [hg]
      simp only [map_mul, mul_inv_rev]
      group
    _ = _ := by rw [he]

/-- Equal translated actual chambers differ by their actual set
stabilizer; no chosen-word representative is involved. -/
theorem chamber_translate_difference_mem_stabilizer
    {G U : Type*} [Group G] [MulAction G U] (S : Set U) (γ δ : G)
    (he : γ • S = δ • S) : δ⁻¹ * γ ∈ MulAction.stabilizer G S := by
  change (δ⁻¹ * γ) • S = S
  rw [mul_smul, he, inv_smul_smul]

/-- The specified two actual stabilizer words produce a comparison on
EVERY actual translated chamber, with representative independence and
full-group equivariance derived from their genuine free basis. -/
theorem exists_peripheral_orbit_comparison
    {G H U : Type*} [Group G] [Group H] [MulAction G U] (S : Set U)
    (b : FreeGroupBasis (Fin 2) (MulAction.stabilizer G S))
    (σ τ : G →* H) (C : H)
    (hpair : ∀ i, C * σ (b i).val * C⁻¹ = τ (b i).val) :
    ∃ f : {A : Set U // ∃ γ : G, γ • S = A} → H,
      (∀ (γ : G) (hγ : ∃ δ : G, δ • S = γ • S),
        f ⟨γ • S, hγ⟩ = τ γ * C * (σ γ)⁻¹) ∧
      ∀ (δ γ : G) (hγ : ∃ a : G, a • S = γ • S)
        (hδγ : ∃ a : G, a • S = (δ * γ) • S),
        f ⟨(δ * γ) • S, hδγ⟩ = τ δ * f ⟨γ • S, hγ⟩ * (σ δ)⁻¹ := by
  classical
  let rep := fun A : {A : Set U // ∃ γ : G, γ • S = A} => A.property.choose
  have hrep (A : {A : Set U // ∃ γ : G, γ • S = A}) : rep A • S = A.val :=
    A.property.choose_spec
  let f := fun A : {A : Set U // ∃ γ : G, γ • S = A} =>
    τ (rep A) * C * (σ (rep A))⁻¹
  have hf (γ : G) (hγ : ∃ δ : G, δ • S = γ • S) :
      f ⟨γ • S, hγ⟩ = τ γ * C * (σ γ)⁻¹ := by
    apply peripheral_orbit_comparison_eq_of_stabilizer (MulAction.stabilizer G S) b σ τ C hpair
    exact chamber_translate_difference_mem_stabilizer S _ γ (hrep ⟨γ • S, hγ⟩)
  refine ⟨f, hf, ?_⟩
  intro δ γ hγ hδγ
  rw [hf, hf, map_mul, map_mul, mul_inv_rev]
  group

end LowDimensionalTopology.Geometry.Teichmuller
