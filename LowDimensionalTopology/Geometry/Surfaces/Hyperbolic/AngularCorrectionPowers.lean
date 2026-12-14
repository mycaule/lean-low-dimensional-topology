module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AngularCorrectionAnalytic
public import LowDimensionalTopology.Geometry.Surfaces.Topology.DehnAmbientHomeomorphTransport

/-! Actual elementary angular corrections compose additively. Integer powers
of a genuine ambient full turn retain the corresponding entire collar formula. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Hyperbolic Fuchsian
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

theorem elementaryMap_zero (θ : Width) (z : ℍ) : elementaryMap θ 0 z = z := by
  apply UpperHalfPlane.ext
  simp [coe_elementaryMap, shear]

theorem elementaryMap_arg (θ : Width) (t : ℝ) (z : ℍ) :
    Complex.arg (elementaryMap θ t z : ℂ) = Complex.arg (z : ℂ) := by
  obtain ⟨a, ha⟩ := elementaryMap_exists_positive_radial_factor θ t z
  rw [ha, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  exact Complex.arg_real_mul _ a.property

theorem elementaryMap_add (θ : Width) (u v : ℝ) (z : ℍ) :
    elementaryMap θ u (elementaryMap θ v z) = elementaryMap θ (u + v) z := by
  apply UpperHalfPlane.ext
  conv_lhs =>
    rw [coe_elementaryMap]
    simp only [elementaryMap_arg]
  simp only [coe_elementaryMap]
  split_ifs
  · rfl
  · rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    unfold shear
    ring
  · rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring

set_option backward.isDefEq.respectTransparency false in
/-- The entire original canonical strip formula survives every natural
power of a given actual global elementary correction. -/
theorem angular_correction_pow_collar
    {X : Type} [TopologicalSpace X] (p : ℍ → X)
    (θ : Width) (s t : ℝ) (C : X ≃ₜ X)
    (hC : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (p z) = p (elementaryMap θ (-t) z)) (n : ℕ) :
    ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      (C ^ n) (p z) = p (elementaryMap θ (-((n : ℝ) * t)) z) := by
  induction n with
  | zero =>
    intro z _
    simp only [pow_zero, Homeomorph.one_apply, Nat.cast_zero, zero_mul, neg_zero, elementaryMap_zero]
  | succ n ih =>
    intro z hz
    rw [pow_succ, Homeomorph.mul_apply, hC z hz,
      ih _ ((elementaryMap_mem_canonical_strip_iff θ (-t) s z).mpr hz), elementaryMap_add]
    congr 2
    push_cast
    ring

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Natural powers preserve any point fixed by the actual original homeomorphism. -/
theorem homeomorph_pow_apply_of_fixed {X : Type} [TopologicalSpace X]
    (f : X ≃ₜ X) {x : X} (hx : f x = x) (n : ℕ) : (f ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Homeomorph.mul_apply, hx, ih]

/-- A genuine conjugacy square retains every natural full iterate. -/
theorem homeomorph_pow_naturality
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ X) (g : Y ≃ₜ Y) (e : X ≃ₜ Y)
    (h : ∀ x, g (e x) = e (f x)) (n : ℕ) :
    ∀ x, (g ^ n) (e x) = e ((f ^ n) x) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [pow_succ, pow_succ, Homeomorph.mul_apply, Homeomorph.mul_apply, h, ih]

/-- The inverse full iterates retain that same conjugacy square. -/
theorem homeomorph_pow_symm_naturality
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ X) (g : Y ≃ₜ Y) (e : X ≃ₜ Y)
    (h : ∀ x, g (e x) = e (f x)) (n : ℕ) :
    ∀ x, (g ^ n).symm (e x) = e ((f ^ n).symm x) := by
  intro x
  apply (g ^ n).injective
  rw [Homeomorph.apply_symm_apply, homeomorph_pow_naturality f g e h n,
    Homeomorph.apply_symm_apply]

/-- A homotopy of actual self homeomorphisms retains their corresponding
natural powers on the unchanged original carrier. -/
theorem homotopic_homeomorph_pow {X : Type} [TopologicalSpace X]
    {f g : X ≃ₜ X}
    (h : ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass g)) (n : ℕ) :
    ContinuousMap.Homotopic (ContinuousMap.ofClass (f ^ n)) (ContinuousMap.ofClass (g ^ n)) := by
  induction n with
  | zero => exact ContinuousMap.Homotopic.refl _
  | succ n ih =>
    have hf : ContinuousMap.ofClass (f ^ (n + 1)) =
        (ContinuousMap.ofClass (f ^ n)).comp (ContinuousMap.ofClass f) := by
      ext x
      change (f ^ (n + 1)) x = (f ^ n) (f x)
      rw [pow_succ, Homeomorph.mul_apply]
    have hg : ContinuousMap.ofClass (g ^ (n + 1)) =
        (ContinuousMap.ofClass (g ^ n)).comp (ContinuousMap.ofClass g) := by
      ext x
      change (g ^ (n + 1)) x = (g ^ n) (g x)
      rw [pow_succ, Homeomorph.mul_apply]
    rw [hf, hg]
    exact ih.comp h

end LowDimensionalTopology.Geometry.Surfaces
