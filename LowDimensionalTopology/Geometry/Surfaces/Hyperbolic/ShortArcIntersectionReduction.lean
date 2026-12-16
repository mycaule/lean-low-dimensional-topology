/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.MaximalFillingIntersection

/-! Reduction of the small-coordinate assertion to two short subarcs between crossings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
local notation "C₀" => EssentialSimpleCircle X
local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hR
variable (M : HyperbolicSurfaceModel R.toRiemannSurface)
local notation "G₀" => OriginalClosedGeodesic M

theorem shortSimpleClasses_mono {T U : ℝ} (h : T ≤ U) :
    shortSimpleClasses R M T ⊆ shortSimpleClasses R M U := by
  rintro _ ⟨q, hq, hle, he⟩
  exact ⟨q, hq, hle.trans h, he⟩

theorem weighted_small_values_of_short_arcs (F : Finset (C₀))
    (hgeo : ∀ b ∈ F, ∃ r : G₀,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range r.curve = range b.val)
    (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ q : G₀, Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∀ c : C₀, range c.val = range q.curve →
        q.length.toReal ≤ D * ((∑ b ∈ F, ι c.freeClass b.freeClass : ℕ) : ℝ))
    (harcs : ∀ (q r : G₀),
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) →
      range q.curve ≠ range r.curve →
      ∀ (c : C₀), range c.val = range q.curve →
      ∀ K : ℕ, 0 < K → 2 * K < (range q.curve ∩ range r.curve).ncard →
        ∃ a ∈ shortSimpleClasses R M
          (2 * K * q.length.toReal / (range q.curve ∩ range r.curve).ncard + r.length.toReal),
          K * ι c.freeClass a ≤ 3 * (range q.curve ∩ range r.curve).ncard) :
    ∀ (f : NonnegativeSpectrum X),
      f ∈ nonzeroWeightedIntersectionSpectrumClosure R hg hR →
        ∀ ε : ℝ, 0 < ε → ∃ a : EssentialSimpleFreeClass X, (f a : ℝ) < ε := by
  let := R.t2Space
  obtain ⟨C, B, hC, hB, hmax⟩ :=
    exists_maximal_filling_intersection R hg hR M F hgeo D hD hbound
  apply weighted_small_values_of_finite_tests R hg hR F
  intro K hK
  let T : ℝ := 2 * K * C + B
  refine ⟨shortSimpleClasses R M T, shortSimpleClasses_finite R M T, ?_⟩
  intro a
  obtain ⟨q, c, hq, hc, rfl⟩ := choose_simple_representative R hg hR M a
  obtain ⟨b, hb, r, hr, he, hl, hq'⟩ := hmax q hq c hc
  let N := ι c.freeClass b.freeClass
  by_cases hn : N ≤ 2 * K
  · have hqT : q.length.toReal ≤ T := by
      have h : (N : ℝ) ≤ 2 * K := by exact_mod_cast hn
      exact le_trans hq' (by unfold T; nlinarith [mul_le_mul_of_nonneg_left h hC])
    refine ⟨c.freeClass, ⟨q, hq, hqT, c, hc, rfl⟩, b, hb, ?_⟩
    rw [geometricIntersectionNumber_self, mul_zero]
    exact Nat.zero_le _
  have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (not_le.mp hn)
  have hne : range q.curve ≠ range r.curve := by
    intro h
    have hcb := c.freeClass_eq_of_range_eq b (hc.trans (h.trans he))
    simp [N, hcb, geometricIntersectionNumber_self] at hpos
  have heN : (range q.curve ∩ range r.curve).ncard = N :=
    q.intersection_ncard_eq_geometricIntersectionNumber R hg hR r hq hr hne c b hc he.symm
  have ha := harcs q r hq hr hne c hc K hK (heN.symm ▸ not_le.mp hn)
  rw [heN] at ha
  obtain ⟨d, hd, hd'⟩ := ha
  refine ⟨d, shortSimpleClasses_mono R M ?_ hd, b, hb, hd'⟩
  apply add_le_add _ hl
  apply (div_le_iff₀ (Nat.cast_pos.mpr hpos : (0 : ℝ) < N)).mpr
  rw [mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left hq' (by positivity)

end LowDimensionalTopology.Geometry.Surfaces
