module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Max

/-! Equivariant labels selected from a finite closed cyclic slice cover. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

universe u

/-- A finite closed cyclic slice cover gives an equivariant label whose
phase is locally determined by its first coordinate. -/
theorem finite_closed_cyclic_slices_labeling
    {X : Type u} [TopologicalSpace X] {p n : ℕ} [NeZero p]
    (f : X ≃ₜ X) (S : Fin n → ZMod p → Set X)
    (hclosed : ∀ i a, IsClosed (S i a))
    (hdisjoint : ∀ i a b, a ≠ b → Disjoint (S i a) (S i b))
    (hcover : ∀ x : X, ∃ i a, x ∈ S i a)
    (hshift : ∀ i a x, f x ∈ S i (a + 1) ↔ x ∈ S i a) :
    ∃ L : X → Fin n × ZMod p,
      (∀ x, L (f x) = ((L x).1, (L x).2 + 1)) ∧
      ∀ x, ∀ᶠ z : X × X in 𝓝 (x, x),
        (L z.1).1 = (L z.2).1 → L z.1 = L z.2 := by
  classical
  let colors (x : X) : Finset (Fin n) := Finset.univ.filter (fun i => ∃ a, x ∈ S i a)
  have hc (x : X) : (colors x).Nonempty := by
    obtain ⟨i, a, ha⟩ := hcover x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha⟩⟩
  let color (x : X) : Fin n := (colors x).min' (hc x)
  have hm (x : X) : ∃ a, x ∈ S (color x) a :=
    (Finset.mem_filter.mp (Finset.min'_mem (colors x) (hc x))).2
  let phase (x : X) : ZMod p := Classical.choose (hm x)
  have hmem (x : X) : x ∈ S (color x) (phase x) := Classical.choose_spec (hm x)
  have hcolors (x : X) : colors (f x) = colors x := by
    ext i
    simp only [colors, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a - 1, (hshift i (a - 1) x).mp ?_⟩
      simpa only [sub_add_cancel] using ha
    · rintro ⟨a, ha⟩
      exact ⟨a + 1, (hshift i a x).mpr ha⟩
  have hcolor (x : X) : color (f x) = color x := by
    dsimp only [color]
    simp only [hcolors]
  have hphase (x : X) : phase (f x) = phase x + 1 := by
    have hh : f x ∈ S (color (f x)) (phase x + 1) := by
      rw [hcolor]
      exact (hshift _ _ _).mpr (hmem x)
    by_contra hne
    exact Set.disjoint_left.mp (hdisjoint _ _ _ hne) (hmem (f x)) hh
  let L (x : X) : Fin n × ZMod p := (color x, phase x)
  refine ⟨L, fun x => Prod.ext (hcolor x) (hphase x), ?_⟩
  intro x
  let N : Set X := ⋂ i : Fin n, ⋂ a : ZMod p, if x ∈ S i a then univ else (S i a)ᶜ
  have hN : IsOpen N := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun a => ?_
    split_ifs
    · exact isOpen_univ
    · exact (hclosed i a).isOpen_compl
  have hxN : x ∈ N := by simp only [N, mem_iInter]; intro i a; split_ifs <;> simp_all
  have hNx (y : X) (hy : y ∈ N) (i : Fin n) (a : ZMod p) (hya : y ∈ S i a) :
      x ∈ S i a := by
    by_contra hxa
    have hh := mem_iInter.mp (mem_iInter.mp hy i) a
    simp only [hxa, ↓reduceIte, mem_compl_iff] at hh
    exact hh hya
  filter_upwards [prod_mem_nhds (hN.mem_nhds hxN) (hN.mem_nhds hxN)] with z hz
  intro he
  change color z.1 = color z.2 at he
  have ha := hNx z.1 hz.1 _ _ (hmem z.1)
  have hb := hNx z.2 hz.2 _ _ (hmem z.2)
  rw [← he] at hb
  have hab : phase z.1 = phase z.2 := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisjoint _ _ _ hne) ha hb
  exact Prod.ext he hab

end LowDimensionalTopology.Geometry.Auxiliary.Topology
