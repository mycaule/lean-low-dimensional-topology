module

public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectra
public import Mathlib.Topology.Order.Basic

/-! Closed homogeneous maximum inequalities descend to the whole original
projective nonnegative spectrum and persist on projective closures. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A scaled coordinate inequality involving a sum and a maximum passes from any
family of nonzero spectra to every representative of its projective closure. -/
theorem spectrum_mul_le_add_max_of_mem_projective_closure
    {X : Type} [TopologicalSpace X] {Y : Type*}
    (F : Y → NonzeroNonnegativeSpectrum X)
    (w : ℝ) (a b c d : EssentialSimpleFreeClass X)
    (hF : ∀ y, w * (F y |>.val a : ℝ) ≤ (F y |>.val b : ℝ) +
      max (F y |>.val c : ℝ) (F y |>.val d : ℝ))
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈
      closure (range (fun y => projectivizeNonnegativeSpectrum (F y)))) :
    w * (f.val a : ℝ) ≤ (f.val b : ℝ) + max (f.val c : ℝ) (f.val d : ℝ) := by
  let K : Set (NonzeroNonnegativeSpectrum X) := {f |
    w * (f.val a : ℝ) ≤ (f.val b : ℝ) + max (f.val c : ℝ) (f.val d : ℝ)}
  have hscale (u v : NonzeroNonnegativeSpectrum X)
      (h : projectivizeNonnegativeSpectrum u = projectivizeNonnegativeSpectrum v) :
      u ∈ K ↔ v ∈ K := by
    obtain ⟨r, hr, he⟩ := (projectivizeNonnegativeSpectrum_eq_iff u v).mp h
    change w * (u.val a : ℝ) ≤ (u.val b : ℝ) + max (u.val c : ℝ) (u.val d : ℝ) ↔ _
    rw [he a, he b, he c, he d, ← mul_max_of_nonneg _ _ hr.le, ← mul_add,
      show w * (r * (v.val a : ℝ)) = r * (w * (v.val a : ℝ)) by ring,
      mul_le_mul_iff_right₀ hr]
    rfl
  have hcoord (x : EssentialSimpleFreeClass X) :
      Continuous (fun f : NonzeroNonnegativeSpectrum X => (f.val x : ℝ)) :=
    NNReal.continuous_coe.comp ((continuous_apply x).comp continuous_subtype_val)
  have hK : IsClosed K := isClosed_le (continuous_const.mul (hcoord a)) ((hcoord b).add ((hcoord c).max (hcoord d)))
  let P : Set (ProjectiveNonnegativeSpectrum X) := {p |
    ∀ f : NonzeroNonnegativeSpectrum X, projectivizeNonnegativeSpectrum f = p → f ∈ K}
  have hpre : projectivizeNonnegativeSpectrum ⁻¹' P = K := by
    ext u
    constructor
    · intro h
      exact h u rfl
    · intro h v hv
      exact (hscale v u hv).mpr h
  have hP : IsClosed P :=
    isQuotientMap_projectivizeNonnegativeSpectrum.isCoinducing.isClosed_preimage.mp (hpre ▸ hK)
  have hsub : range (fun y => projectivizeNonnegativeSpectrum (F y)) ⊆ P := by
    rintro _ ⟨y, rfl⟩ u hu
    exact (hscale u (F y) hu).mpr (hF y)
  exact closure_minimal hsub hP hf f rfl

end LowDimensionalTopology.Geometry.Surfaces
