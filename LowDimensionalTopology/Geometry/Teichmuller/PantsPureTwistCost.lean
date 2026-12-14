/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate

/-! Compact sublevels of a finite filling system detect pure twist directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X J : Type} [TopologicalSpace X]
local notation "T₁" => J → ℝ
local notation "G₁" => T₁ × T₁
local notation "P₁" => (J → Ioi (0 : ℝ)) × T₁
local notation "A₁" => EssentialSimpleFreeClass X
local notation "N₁" => NonnegativeSpectrum X

namespace PantsSublinearEstimate

variable [Fintype J] {D : Set (NonnegativeSpectrum X)} {a : J → EssentialSimpleFreeClass X}
    {H : D ≃ₜ ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate D a H)

/-- Sum over a finite filling set on the entire ambient vector space. -/
def totalCost (F : Finset (A₁)) (z : G₁) : ℝ := ∑ b ∈ F, Q.q b z

theorem totalCost_sublinear (F : Finset (A₁)) : IsSublinearCost (Q.totalCost F) :=
  IsSublinearCost.sum F (v := Q.q) fun b _ => Q.cost b

variable (F : Finset (EssentialSimpleFreeClass X))
    (hF : ∀ B : ℝ, IsCompact {x : D | ∑ b ∈ F, (x.val b : ℝ) ≤ B})

private theorem total_thick_bound :
    ∃ C : ℝ, ∀ x : P₁, (∀ j, 1 < (x.1 j).val) →
      ∑ b ∈ F, ((H.symm x).val b : ℝ) ≤ Q.totalCost F (pantsVector x) + C := by
  choose C h using Q.bound 1 zero_lt_one
  refine ⟨∑ b ∈ F, C b, fun x hx => ?_⟩
  unfold totalCost
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ => (h b x hx).2

include hF in
/-- A pure twist of zero cost would keep a full unbounded twist ray
in a compact length sublevel, with all cuff lengths fixed at two. -/
theorem pure_twist_pos (v : T₁) (hv : v ≠ 0) : 0 < Q.totalCost F (0, v) := by
  obtain ⟨C, hC⟩ := Q.total_thick_bound F
  let l : J → Ioi (0 : ℝ) := fun _ => ⟨2, by norm_num⟩
  let x (r : ℝ) : P₁ := (l, r • v)
  let p : G₁ := pantsVector (l, 0)
  obtain ⟨B, hB⟩ := (hF (Q.totalCost F p + C)).exists_bound_of_continuousOn
    (continuous_snd.comp H.continuous).continuousOn
  let r := max B 0 / ‖v‖ + 1
  have hr : 0 ≤ r := by unfold r; positivity
  by_contra! hn
  have hsub : Q.totalCost F (pantsVector (x r)) ≤ Q.totalCost F p := by
    have he : pantsVector (x r) = p + r • ((0, v) : G₁) := by
      change (_, r • v) = ((_ : T₁), (0 : T₁)) + r • ((0, v) : G₁)
      simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
      rfl
    rw [he]
    apply ((Q.totalCost_sublinear F).add_le _ _).trans
    rw [(Q.totalCost_sublinear F).smul r hr]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr hn)
  have hbounded := hB (H.symm (x r))
    ((hC _ (show ∀ j, 1 < ((x r).1 j).val by intro; change (1 : ℝ) < 2; norm_num)).trans
      (add_le_add_left hsub C))
  simp only [Function.comp_apply, H.apply_symm_apply, x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hr] at hbounded
  have hnv := norm_pos_iff.mpr hv
  unfold r at hbounded
  rw [add_mul, div_mul_cancel₀ _ hnv.ne'] at hbounded
  linarith [le_max_left B 0]

/-- Evaluate all curve costs on the ambient vector space, allowing zero cuffs. -/
def spectrum (z : G₁) : N₁ := fun b => ⟨Q.q b z, (Q.cost b).nonneg z⟩

theorem continuous_spectrum : Continuous Q.spectrum :=
  continuous_pi fun b => (Q.cost b).continuous.subtype_mk _

theorem spectrum_cuff (x : P₁) (j : J) :
    (Q.spectrum (pantsVector x) (a j) : ℝ) = (x.1 j).val := Q.q_cuff x j

include hF in
/-- Detection of real twists uses the actual integer shifts and compactness.
It does not require a fixed finite list of auxiliary transverse curves. -/
theorem spectrum_injective : Function.Injective (fun x : P₁ => Q.spectrum (pantsVector x)) := by
  rintro ⟨l, t⟩ ⟨l', t'⟩ he
  have hl : l = l' := by
    funext j
    apply Subtype.ext
    exact (Q.spectrum_cuff (l, t) j).symm.trans
      ((congrArg (fun f : N₁ => (f (a j) : ℝ)) he).trans (Q.spectrum_cuff (l', t') j))
  subst l'
  apply congrArg (Prod.mk l)
  apply (Q.totalCost_sublinear F).eq_of_integral_twists (Q.pure_twist_pos F hF)
    (fun j => (l j).val) t t' (fun j => (l j).property)
  intro k
  apply Finset.sum_congr rfl
  intro b _
  obtain ⟨c, hc⟩ := Q.q_shift k b
  exact (hc (l, t)).trans ((congrArg (fun f : N₁ => (f c : ℝ)) he).trans (hc (l, t')).symm)

end PantsSublinearEstimate

end LowDimensionalTopology.Geometry.Teichmuller
