/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.Generation.CocompactOrbitTable

/-! Uniformly thick cobounded actions admit a subsequence with bounded
displacements of every fixed element after automorphisms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Fuchsian

open scoped UpperHalfPlane
open Filter Metric Hyperbolic

namespace CocompactOrbit

variable {G : Type} [Group G] {D δ : ℝ}

/-- The set of group elements with uniformly bounded displacement after
remarking contains the short generators and therefore the whole group. -/
theorem disp_bounded_of_short (A : CocompactOrbit G D)
    (B : ℕ → CocompactOrbit G D) (e : ℕ → G ≃* G)
    (h : ∀ n g, A.disp g ≤ 2 * D + 1 → (B n).disp (e n g) ≤ 2 * D + 1)
    (g : G) : ∃ C : ℝ, ∀ n, (B n).disp (e n g) ≤ C := by
  induction g using A.short_induction with
  | h1 => exact ⟨0, fun n => by rw [map_one, disp_one]⟩
  | hstep g s hs ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + (2 * D + 1), fun n => ?_⟩
    rw [map_mul]
    exact ((B n).disp_mul_le _ _).trans (add_le_add (hC n) (h n s hs))

/-- Pass to one finite multiplication table. The automorphisms work
simultaneously for all group elements, each with its own uniform bound. -/
theorem exists_subsequence_bounded (hD : 0 < D) (hδ : 0 < δ)
    (A : ℕ → CocompactOrbit G D)
    (hsep : ∀ n a b, a ≠ b → δ ≤ dist ((A n).point a) ((A n).point b)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ e : ℕ → G ≃* G,
      ∀ g, ∃ C : ℝ, ∀ n, (A (σ n)).disp (e n g) ≤ C := by
  obtain ⟨T, ht, hT⟩ := common_list_index (G := G) hD hδ
  let := ht.fintype
  let P := fun n => Classical.choice (hT (A n) (hsep n))
  let f := fun n => (P n).table
  obtain ⟨t, hi⟩ := Finite.exists_infinite_fiber f
  let U := f ⁻¹' {t}
  let σ : ℕ → ℕ := fun i => (Nat.Subtype.orderIsoOfNat U i).val
  have hσ : StrictMono σ := fun _ _ h => (Nat.Subtype.orderIsoOfNat U).strictMono h
  have ht' (n : ℕ) : (P (σ n)).table = t := (Nat.Subtype.orderIsoOfNat U n).property
  choose e he using fun n => ShortList.exists_equiv hD (P (σ 0)) (P (σ n))
    ((ht' 0).trans (ht' n).symm)
  exact ⟨σ, hσ, e, disp_bounded_of_short (A (σ 0)) (fun n => A (σ n)) e he⟩

end CocompactOrbit

end LowDimensionalTopology.Geometry.Fuchsian
