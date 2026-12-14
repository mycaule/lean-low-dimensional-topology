/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsAnalyticSelection

/-! Analytic dependence of the closed minimum on lengths and signed clock displacements. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

open Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V}

open Hyperbolic

structure PantsTransferAnalytic (M : U → PantsTransfer) : Prop where
  a : PantsAnalytic (fun t => (M t).a)
  b : PantsAnalytic (fun t => (M t).b)
  c : PantsAnalytic (fun t => (M t).c)
  d : PantsAnalytic (fun t => (M t).d)

namespace PantsTransferAnalytic

variable {M N : U → PantsTransfer}

theorem join (h : PantsTransferAnalytic M) (k : PantsTransferAnalytic N) :
    PantsTransferAnalytic (fun t => (M t).join (N t)) :=
  ⟨(h.a.mul k.a).add (h.b.mul k.c), (h.a.mul k.b).add (h.b.mul k.d),
    (h.c.mul k.a).add (h.d.mul k.c), (h.c.mul k.b).add (h.d.mul k.d)⟩

theorem chain {n : ℕ} (A : Fin (n + 1) → U → PantsTransfer)
    (h : ∀ i, PantsTransferAnalytic (A i)) :
    PantsTransferAnalytic (fun t => PantsTransfer.chain (fun i => A i t)) := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact (h 0).join (ih (fun i => A i.succ) (fun i => h i.succ))

theorem closedCosh (h : PantsTransferAnalytic M) :
    PantsAnalytic (fun t => (M t).closedCosh) := by
  simp only [PantsTransfer.closedCosh,sq]
  exact ((h.a.mul h.a).add (h.d.mul h.d)).add (((PantsAnalytic.const 2).mul h.b).mul h.c)

theorem flipLeft (h : PantsTransferAnalytic M) :
    PantsTransferAnalytic (fun t => (M t).flipLeft) := ⟨h.c,h.d,h.a,h.b⟩

theorem flipRight (h : PantsTransferAnalytic M) :
    PantsTransferAnalytic (fun t => (M t).flipRight) := ⟨h.b,h.a,h.d,h.c⟩

theorem shift (h : PantsTransferAnalytic M) {x y : U → ℝ}
    (hx : PantsAnalytic x) (hy : PantsAnalytic y) :
    PantsTransferAnalytic (fun t => (M t).shift (x t) (y t)) :=
  ⟨h.a.mul (hx.neg.add hy).half.exponential,h.b.mul (hx.neg.sub hy).half.exponential,
    h.c.mul (hx.add hy).half.exponential,h.d.mul (hx.sub hy).half.exponential⟩

theorem signedShift (h : PantsTransferAnalytic M) {x y : U → ℝ}
    (hx : PantsAnalytic x) (hy : PantsAnalytic y) (l r : Bool) :
    PantsTransferAnalytic (fun t => (M t).signedShift l r (x t) (y t)) := by
  cases l <;> cases r
  · exact h.shift hx hy
  · exact (h.shift hx hy).flipRight
  · exact (h.shift hx hy).flipLeft
  · exact (h.shift hx hy).flipLeft.flipRight

theorem standard {b c : U → ℝ} (hb : PantsAnalytic b) (hc : PantsAnalytic c)
    (pb : ∀ t, 0 < b t) (pc : ∀ t, 0 < c t) :
    PantsTransferAnalytic (fun t => PantsTransfer.standard (b t) (c t) (pb t) (pc t)) := by
  have h := ((PantsAnalytic.const 1).add (hb.mul hc)).root
    (fun t => add_pos one_pos (mul_pos (pb t) (pc t)))
  exact ⟨h,hb,hc,h⟩

variable {a b c : U → ℝ}

theorem seam (ha : PantsAnalytic a) (hb : PantsAnalytic b) (hc : PantsAnalytic c)
    (pa : ∀ t, 0 < a t) (pb : ∀ t, 0 < b t) :
    PantsTransferAnalytic (fun t => PantsTransfer.seam (pa t) (pb t) (c t)) := by
  have h : PantsAnalytic (fun t => pantsSeamCoefficient (a t) (b t) (c t)) :=
    (hc.ch.add (ha.sub hb).ch).div (ha.sh.mul hb.sh)
      (fun t => mul_pos (sinh_pos_iff.mpr (pa t)) (sinh_pos_iff.mpr (pb t)))
  have hr := h.half.root (fun t => half_pos (pantsSeamCoefficient_pos (pa t) (pb t)))
  exact standard hr hr _ _

theorem returning (ha : PantsAnalytic a) (hb : PantsAnalytic b) (hc : PantsAnalytic c)
    (pa : ∀ t, 0 < a t) :
    PantsTransferAnalytic (fun t => PantsTransfer.returning (pa t) (b t) (c t)) := by
  have h {s : U → ℝ} (hs : PantsAnalytic s) :
      PantsAnalytic (fun t => 2 * pantsReturnWeight (a t) (b t) (c t) (s t)) :=
    (PantsAnalytic.const 2).mul ((hc.ch.add (hs.exponential.mul hb.ch)).div
      ((PantsAnalytic.const 2).mul ha.sh) (fun t => mul_pos two_pos (sinh_pos_iff.mpr (pa t))))
  exact standard (h ha) (h ha.neg) _ _

end PantsTransferAnalytic

end LowDimensionalTopology.Geometry.Teichmuller
