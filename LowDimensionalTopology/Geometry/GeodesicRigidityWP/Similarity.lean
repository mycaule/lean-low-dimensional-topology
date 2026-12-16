module

public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Analysis.Real.Sqrt

/-!
# Extending similarities and comparing boundary distances

The scale parameter in this file multiplies distances. Its square multiplies
a Riemannian tensor. The boundary is intrinsic to the input space and uses
the canonical map to its metric completion.
-/

@[expose] public section

noncomputable section

open UniformSpace

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

/-- A bijection of metric spaces of constant positive distance ratio. -/
structure Similarity (X Y : Type*) [MetricSpace X] [MetricSpace Y] (r : ℝ) where
  equiv : X ≃ Y
  positive : 0 < r
  scales : ∀ x y, dist (equiv x) (equiv y) = r * dist x y

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {r : ℝ}

namespace Similarity

variable (f : Similarity X Y r)

theorem uniform : UniformContinuous f.equiv :=
  (LipschitzWith.of_dist_le_mul (K := ⟨r, f.positive.le⟩)
    fun x y => (f.scales x y).le).uniformContinuous

/-- The inverse has the reciprocal distance ratio. -/
def symm : Similarity Y X r⁻¹ where
  equiv := f.equiv.symm
  positive := inv_pos.mpr f.positive
  scales x y := by
    apply mul_left_cancel₀ f.positive.ne'
    rw [mul_inv_cancel_left₀ f.positive.ne', ← f.scales, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Continuity in both directions follows from the distance identity. -/
def homeomorph : X ≃ₜ Y where
  toEquiv := f.equiv
  continuous_toFun := f.uniform.continuous
  continuous_invFun := f.symm.uniform.continuous

theorem map_left_inv : Function.LeftInverse
    (Completion.map f.equiv.symm) (Completion.map f.equiv) := by
  intro x
  change (Completion.map f.equiv.symm ∘ Completion.map f.equiv) x = x
  have h : UniformContinuous f.equiv.symm := f.symm.uniform
  rw [Completion.map_comp h f.uniform, Equiv.symm_comp_self, Completion.map_id]
  rfl

/-- Extension to the completions, with the same scale even at missing endpoints. -/
def completion : Similarity (Completion X) (Completion Y) r where
  equiv := ⟨Completion.map f.equiv, Completion.map f.equiv.symm, f.map_left_inv, f.symm.map_left_inv⟩
  positive := f.positive
  scales x y := by
    change dist (Completion.map f.equiv x) (Completion.map f.equiv y) = _
    refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a b
    rw [Completion.map_coe f.uniform, Completion.map_coe f.uniform, Completion.dist_eq,
      Completion.dist_eq, f.scales]

theorem completion_coe (x : X) : f.completion.equiv x = (f.equiv x : Completion Y) :=
  Completion.map_coe f.uniform x

theorem completion_unique (g : Completion X → Completion Y) (hg : Continuous g)
    (h : ∀ x : X, g x = (f.equiv x : Completion Y)) : g = f.completion.equiv := by
  funext x
  exact Completion.induction_on x (isClosed_eq hg f.completion.uniform.continuous)
    fun a => (h a).trans (f.completion_coe a).symm

end Similarity

/-- Points added in passing to the metric completion. -/
def Missing (x : Completion X) : Prop := x ∉ Set.range ((↑) : X → Completion X)

theorem Similarity.missing_iff (f : Similarity X Y r) (x : Completion X) :
    Missing (f.completion.equiv x) ↔ Missing x := by
  unfold Missing
  apply not_congr
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨f.equiv.symm b, f.completion.equiv.injective ?_⟩
    rw [f.completion_coe, Equiv.apply_symm_apply, hb]
  · rintro ⟨a, rfl⟩
    exact ⟨_, (f.completion_coe a).symm⟩

/-- The value `s` is the negative reciprocal of the least squared distance
between two distinct missing points. Attainment is part of the definition. -/
def BoundaryScore (X : Type*) [MetricSpace X] (s : ℝ) : Prop :=
  ∃ x y : Completion X, Missing x ∧ Missing y ∧ x ≠ y ∧
    s = -((dist x y ^ 2)⁻¹) ∧
    ∀ a b : Completion X, Missing a → Missing b → a ≠ b → dist x y ≤ dist a b

namespace BoundaryScore

variable {s t : ℝ}

theorem negative (h : BoundaryScore X s) : s < 0 := by
  obtain ⟨x, y, _, _, hne, rfl, _⟩ := h
  exact neg_neg_of_pos (inv_pos.mpr (pow_pos (dist_pos.mpr hne) _))

theorem unique (h : BoundaryScore X s) (k : BoundaryScore X t) : s = t := by
  obtain ⟨x, y, hx, hy, hxy, rfl, h⟩ := h
  obtain ⟨a, b, ha, hb, hab, rfl, k⟩ := k
  rw [le_antisymm (h a b ha hb hab) (k x y hx hy hxy)]

/-- The scale law uses only density, positive scaling and surjectivity. -/
theorem map (h : BoundaryScore X s) (f : Similarity X Y r) : BoundaryScore Y (s / r ^ 2) := by
  obtain ⟨x, y, hx, hy, hxy, rfl, h⟩ := h
  refine ⟨_, _, (f.missing_iff x).mpr hx, (f.missing_iff y).mpr hy,
    f.completion.equiv.injective.ne hxy, ?_, ?_⟩
  · rw [f.completion.scales, mul_pow, mul_inv_rev, div_eq_mul_inv, neg_mul]
  intro a b
  obtain ⟨u, rfl⟩ := f.completion.equiv.surjective a
  obtain ⟨v, rfl⟩ := f.completion.equiv.surjective b
  rw [f.missing_iff, f.missing_iff, f.completion.scales, f.completion.scales,
    mul_le_mul_iff_right₀ f.positive]
  exact fun hu hv hne => h u v hu hv (mt (congrArg _) hne)

theorem isometry (h : BoundaryScore X s) (e : X ≃ᵢ Y) : BoundaryScore Y s := by
  simpa only [one_pow, div_one] using h.map
    ⟨e.toEquiv, one_pos, fun x y => (e.dist_eq x y).trans (one_mul _).symm⟩

end BoundaryScore

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
