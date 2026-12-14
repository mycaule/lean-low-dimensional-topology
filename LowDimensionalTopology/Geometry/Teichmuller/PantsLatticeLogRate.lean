/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsLogRate

/-! Lattice-valued logarithmic rates of positive pants transfer expressions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

/-- A positive function with logarithmic rate in the specified cyclic lattice. -/
def PantsLatticeLogRate (δ : ℝ) (f : PantsRayParameter → ℝ) : Prop :=
  ∃ m : ℤ, PantsLogRate f ((m : ℝ) * δ)

namespace PantsLatticeLogRate
variable {δ : ℝ} {f g : PantsRayParameter → ℝ}

theorem congr (h : PantsLatticeLogRate δ f) (he : ∀ t, f t = g t) : PantsLatticeLogRate δ g := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.congr he⟩

theorem constant (δ c : ℝ) (hc : 0 < c) : PantsLatticeLogRate δ (fun _ => c) :=
  ⟨0, by simpa only [Int.cast_zero, zero_mul] using PantsLogRate.constant c hc⟩

theorem exponential (δ : ℝ) (m : ℤ) :
    PantsLatticeLogRate δ (fun t => Real.exp (((m : ℝ) * δ) * t.val)) :=
  ⟨m, PantsLogRate.exponential _⟩

theorem mul (hf : PantsLatticeLogRate δ f) (hg : PantsLatticeLogRate δ g) :
    PantsLatticeLogRate δ (fun t => f t * g t) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  exact ⟨m + n, by simpa only [Int.cast_add, add_mul] using hm.mul hn⟩

theorem div (hf : PantsLatticeLogRate δ f) (hg : PantsLatticeLogRate δ g) :
    PantsLatticeLogRate δ (fun t => f t / g t) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  exact ⟨m - n, by simpa only [Int.cast_sub, sub_mul] using hm.div hn⟩

theorem add (hδ : 0 ≤ δ) (hf : PantsLatticeLogRate δ f) (hg : PantsLatticeLogRate δ g) :
    PantsLatticeLogRate δ (fun t => f t + g t) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨max m n, ?_⟩
  simpa only [Int.cast_max, max_mul_of_nonneg _ _ hδ] using hm.add hn

theorem root (hf : PantsLatticeLogRate δ f) : PantsLatticeLogRate (δ / 2) (fun t => Real.sqrt (f t)) := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨m, ?_⟩
  convert hm.root using 1
  ring

theorem refine_half (hf : PantsLatticeLogRate δ f) : PantsLatticeLogRate (δ / 2) f := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨2 * m, ?_⟩
  convert hm using 1
  push_cast
  ring

theorem cosh (hδ : 0 ≤ δ) (m : ℤ) :
    PantsLatticeLogRate δ (fun t => Real.cosh (((m : ℝ) * δ) * t.val)) := by
  refine ⟨|m|, ?_⟩
  simpa only [Int.cast_abs, abs_mul, abs_of_nonneg hδ] using PantsLogRate.cosh ((m : ℝ) * δ)

theorem sinh (m : ℤ) (ha : 0 < (m : ℝ) * δ) :
    PantsLatticeLogRate δ (fun t => Real.sinh (((m : ℝ) * δ) * t.val)) :=
  ⟨m, PantsLogRate.sinh _ ha⟩

end PantsLatticeLogRate

/-- All four actual transfer entries have quarter-integral logarithmic rates. -/
structure PantsMatrixLatticeRate (M : PantsRayParameter → PantsTransfer) : Prop where
  a : PantsLatticeLogRate (1 / 4) (fun t => (M t).a)
  b : PantsLatticeLogRate (1 / 4) (fun t => (M t).b)
  c : PantsLatticeLogRate (1 / 4) (fun t => (M t).c)
  d : PantsLatticeLogRate (1 / 4) (fun t => (M t).d)

namespace PantsMatrixLatticeRate
variable {M N : PantsRayParameter → PantsTransfer}

theorem join (hM : PantsMatrixLatticeRate M) (hN : PantsMatrixLatticeRate N) :
    PantsMatrixLatticeRate (fun t => (M t).join (N t)) :=
  ⟨((hM.a.mul hN.a).add (by norm_num) (hM.b.mul hN.c)),
    ((hM.a.mul hN.b).add (by norm_num) (hM.b.mul hN.d)),
    ((hM.c.mul hN.a).add (by norm_num) (hM.d.mul hN.c)),
    ((hM.c.mul hN.b).add (by norm_num) (hM.d.mul hN.d))⟩

theorem chain {n : ℕ} (M : Fin (n + 1) → PantsRayParameter → PantsTransfer)
    (hM : ∀ i, PantsMatrixLatticeRate (M i)) :
    PantsMatrixLatticeRate (fun t => PantsTransfer.chain (fun i => M i t)) := by
  induction n with
  | zero => exact hM 0
  | succ n ih => exact (hM 0).join (ih (fun i => M i.succ) (fun i => hM i.succ))

theorem closedCosh (hM : PantsMatrixLatticeRate M) :
    PantsLatticeLogRate (1 / 4) (fun t => (M t).closedCosh) := by
  have h := ((hM.a.mul hM.a).add (by norm_num) (hM.d.mul hM.d)).add (by norm_num)
    (((PantsLatticeLogRate.constant (1/4) 2 (by norm_num)).mul hM.b).mul hM.c)
  apply h.congr
  intro t
  simp only [PantsTransfer.closedCosh, sq]

theorem standard {b c : PantsRayParameter → ℝ} (hb : ∀ t, 0 < b t) (hc : ∀ t, 0 < c t)
    (hbr : PantsLatticeLogRate (1 / 4) b) (hcr : PantsLatticeLogRate (1 / 4) c)
    (hprod : PantsLatticeLogRate (1 / 2) (fun t => b t * c t)) :
    PantsMatrixLatticeRate (fun t => PantsTransfer.standard (b t) (c t) (hb t) (hc t)) := by
  have hd : PantsLatticeLogRate (1 / 4) (fun t => Real.sqrt (1 + b t * c t)) := by
    have hh := ((PantsLatticeLogRate.constant (1/2) 1 zero_lt_one).add (by norm_num) hprod).root
    norm_num only at hh
    exact hh
  exact ⟨hd, hbr, hcr, hd⟩

theorem flipRight (hM : PantsMatrixLatticeRate M) :
    PantsMatrixLatticeRate (fun t => (M t).flipRight) := ⟨hM.b,hM.a,hM.d,hM.c⟩

theorem shift {x y : PantsRayParameter → ℝ} (hM : PantsMatrixLatticeRate M)
    (h₁ : PantsLatticeLogRate (1/4) (fun t => Real.exp ((-x t + y t) / 2)))
    (h₂ : PantsLatticeLogRate (1/4) (fun t => Real.exp ((-x t - y t) / 2)))
    (h₃ : PantsLatticeLogRate (1/4) (fun t => Real.exp ((x t + y t) / 2)))
    (h₄ : PantsLatticeLogRate (1/4) (fun t => Real.exp ((x t - y t) / 2))) :
    PantsMatrixLatticeRate (fun t => (M t).shift (x t) (y t)) :=
  ⟨hM.a.mul h₁, hM.b.mul h₂, hM.c.mul h₃, hM.d.mul h₄⟩

end PantsMatrixLatticeRate
end LowDimensionalTopology.Geometry.Teichmuller
