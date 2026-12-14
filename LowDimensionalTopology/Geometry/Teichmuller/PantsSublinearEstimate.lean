/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SublinearTwistDetection
public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsInteriorCoordinates

/-! Recovering the asymptotic coordinate functions by scaling actual Fenchel–Nielsen parameters. -/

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

/-- Include the positive length and real twist blocks in the ambient real vector space. -/
def pantsVector (x : P₁) : G₁ := (fun j => x.1 j, x.2)

theorem continuous_pantsVector : Continuous (pantsVector (J := J)) := by
  unfold pantsVector
  fun_prop

def scalePants (r : Ioi (0 : ℝ)) (x : P₁) : P₁ :=
  (fun j => ⟨r.val * (x.1 j).val, mul_pos r.property (x.1 j).property⟩, r.val • x.2)

theorem pantsVector_scale (r : Ioi (0 : ℝ)) (x : P₁) :
    pantsVector (scalePants r x) = r.val • pantsVector x := rfl

/-- Shift each twist by an integral number of its own cuff lengths. -/
def shiftPants (k : J → ℤ) (x : P₁) : P₁ :=
  (x.1, fun j => x.2 j + (k j : ℝ) * (x.1 j).val)

theorem shiftPants_scale (k : J → ℤ) (r : Ioi (0 : ℝ)) (x : P₁) :
    shiftPants k (scalePants r x) = scalePants r (shiftPants k x) := by
  refine Prod.ext rfl (funext fun j => ?_)
  change r.val * x.2 j + (k j : ℝ) * (r.val * (x.1 j).val) =
    r.val * (x.2 j + (k j : ℝ) * (x.1 j).val)
  ring

variable [Fintype J]

/-- The geometric inputs for a single fixed coordinate system. Each curve
has its own nonnegative sublinear cost on the ambient real vector space.
No realization in the intersection closure is included here. -/
structure PantsSublinearEstimate (D : Set (N₁)) (a : J → A₁) (H : D ≃ₜ P₁) where
  cuff : ∀ x j, ((H.symm x).val (a j) : ℝ) = (x.1 j).val
  shift : ∀ (k : J → ℤ) (b : A₁), ∃ c : A₁,
    ∀ x, (H.symm (shiftPants k x)).val b = (H.symm x).val c
  q : A₁ → G₁ → ℝ
  cost : ∀ b, IsSublinearCost (q b)
  bound : ∀ ε : ℝ, 0 < ε → ∀ b : A₁, ∃ C : ℝ, ∀ x : P₁,
    (∀ j, ε < (x.1 j).val) → q b (pantsVector x) ≤ ((H.symm x).val b : ℝ) ∧
      ((H.symm x).val b : ℝ) ≤ q b (pantsVector x) + C

namespace PantsSublinearEstimate

variable {D : Set (NonnegativeSpectrum X)} {a : J → EssentialSimpleFreeClass X}
    {H : D ≃ₜ ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate D a H)

/-- Every prescribed positive length grows along the same scaling ray. -/
theorem eventually_scale_thick (x : P₁) :
    ∀ᶠ t : Ioi (0 : ℝ) in atTop, ∀ j, 1 < ((scalePants t x).1 j).val := by
  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_gt_atTop (⟨((x.1 j).val)⁻¹, inv_pos.mpr (x.1 j).property⟩ :
    Ioi (0 : ℝ))] with t ht
  exact (div_lt_iff₀ (x.1 j).property).mp (by rw [one_div]; exact ht)

/-- The scaled curve length converges to the cost along every positive ray. -/
theorem tendsto_scaled_length (x : P₁) (b : A₁) :
    Tendsto (fun t : Ioi (0 : ℝ) =>
      ((H.symm (scalePants t x)).val b : ℝ) / t.val)
      atTop (𝓝 (Q.q b (pantsVector x))) := by
  have ht : Tendsto (fun t : Ioi (0 : ℝ) => t.val) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [eventually_ge_atTop (⟨max u 1, lt_max_of_lt_right zero_lt_one⟩ :
      Ioi (0 : ℝ))] with t h
    exact (le_max_left u 1).trans h
  obtain ⟨C, hC⟩ := Q.bound 1 zero_lt_one b
  have hlim : Tendsto (fun t : Ioi (0 : ℝ) => Q.q b (pantsVector x) + C / t.val) atTop
      (𝓝 (Q.q b (pantsVector x))) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := C)).div_atTop ht).const_add
      (Q.q b (pantsVector x))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_scale_thick x] with t h
    have h₁ := (hC _ h).1
    rw [pantsVector_scale, (Q.cost b).smul _ t.property.le, mul_comm] at h₁
    exact (le_div_iff₀ t.property).mpr h₁
  · filter_upwards [eventually_scale_thick x] with t h
    have h₂ := (hC _ h).2
    rw [pantsVector_scale, (Q.cost b).smul _ t.property.le, mul_comm] at h₂
    rw [div_le_iff₀ t.property, add_mul, div_mul_cancel₀ _ t.property.ne']
    exact h₂

theorem q_cuff (x : P₁) (j : J) : Q.q (a j) (pantsVector x) = (x.1 j).val := by
  apply tendsto_nhds_unique (Q.tendsto_scaled_length x _)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Q.cuff]
  exact (mul_div_cancel_left₀ (x.1 j).val t.property.ne').symm

theorem q_shift (k : J → ℤ) (b : A₁) :
    ∃ c : A₁, ∀ x, Q.q b (pantsVector (shiftPants k x)) = Q.q c (pantsVector x) := by
  obtain ⟨c, hc⟩ := Q.shift k b
  refine ⟨c, fun x => ?_⟩
  apply tendsto_nhds_unique (Q.tendsto_scaled_length (shiftPants k x) b)
  refine (Q.tendsto_scaled_length x c).congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← shiftPants_scale, hc]

end PantsSublinearEstimate

end LowDimensionalTopology.Geometry.Teichmuller
