/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsGapCode

/-! Pointwise period expressions already give one model for the entire marked family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

open Real

variable {J : Type}
local notation "P₁" => (J → Ioi (0 : ℝ)) × (J → ℝ)
local notation "W₁" => (J → ℝ) × (J → ℝ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V}

/-- Just one metric at a time. No choices are required to agree when
moving to another parameter value, even for the number of crossings. -/
def PointwisePantsPeriod (x : P₁) (s : ℝ) : Prop :=
  ∃ (n : ℕ) (g : Fin (n + 1) → PantsGapCode J),
    IsLeast (range fun u => ∑ i, (g i).distance i x u) s

abbrev PantsPeriodCode (J : Type) := Σ n : ℕ, Fin (n + 1) → PantsGapCode J

def pantsCodeCosh (p : PantsPeriodCode J) (x : P₁) :=
  (PantsTransfer.chain (fun i => (p.2 i).matrix x)).closedCosh

theorem pantsCodeCosh_analytic (p : PantsPeriodCode J) {F : U → P₁}
    (hl : ∀ j, PantsAnalytic (fun t => ((F t).1 j).val))
    (ht : ∀ j, PantsAnalytic (fun t => (F t).2 j)) :
    PantsAnalytic (fun t => pantsCodeCosh p (F t)) :=
  (PantsTransferAnalytic.chain (fun i t => (p.2 i).matrix (F t))
    (fun i => (p.2 i).analytic hl ht)).closedCosh

theorem pantsCodeCosh_iff {n : ℕ} (g : Fin (n + 1) → PantsGapCode J) (x : P₁)
    {s : ℝ} (hs : 0 ≤ s) :
    2 * cosh s = pantsCodeCosh ⟨n,g⟩ x ↔
      IsLeast (range fun u => ∑ i, (g i).distance i x u) s := by
  obtain ⟨t,ht,he,hmin⟩ := PantsTransfer.cyclic_min (fun i => (g i).matrix x)
  change 2 * cosh t = pantsCodeCosh ⟨n,g⟩ x at he
  change IsLeast (range fun u => ∑ i, (g i).distance i x u) t at hmin
  constructor
  · intro h
    rw [PantsTransfer.eq_of_cosh_eq hs ht (h.trans he.symm)]
    exact hmin
  · intro h
    rw [h.unique hmin]
    exact he

/-- The analytic identity principle selects one global code. In
particular the local winding numbers need no separate gluing proof. -/
theorem hasPantsPeriodModel_of_pointwise [Fintype J] [CompleteSpace V]
    (ho : IsOpen U) (hc : IsConnected U) {F : U → P₁} (hs : Function.Surjective F)
    (hl : ∀ j, PantsAnalytic (fun t => ((F t).1 j).val))
    (ht : ∀ j, PantsAnalytic (fun t => (F t).2 j))
    {f : P₁ → ℝ} (hf : PantsAnalytic (fun t => f (F t)))
    (hn : ∀ t, 0 ≤ f (F t)) (hp : ∀ t, PointwisePantsPeriod (F t) (f (F t))) :
    HasPantsPeriodModel f ∧ ∃ p : PantsPeriodCode J, ∀ x, 2 * cosh (f x) = pantsCodeCosh p x := by
  have hcand (t : U) : ∃ p : PantsPeriodCode J, 2 * cosh (f (F t)) = pantsCodeCosh p (F t) := by
    obtain ⟨n,g,hg⟩ := hp t
    exact ⟨⟨n,g⟩,(pantsCodeCosh_iff g _ (hn t)).mpr hg⟩
  obtain ⟨⟨n,g⟩,hg⟩ := ((PantsAnalytic.const 2).mul hf.ch).global_choice ho hc
    (fun p t => pantsCodeCosh p (F t)) (fun p => pantsCodeCosh_analytic p hl ht) hcand
  refine ⟨⟨n + 1,fun i => (g i).distance i,fun i => (g i).approximation i,fun x => ?_⟩,
    ⟨n,g⟩,fun x => ?_⟩
  · obtain ⟨t,rfl⟩ := hs x
    exact (pantsCodeCosh_iff g (F t) (hn t)).mp (hg t)
  · obtain ⟨t,rfl⟩ := hs x
    exact hg t

end LowDimensionalTopology.Geometry.Teichmuller
