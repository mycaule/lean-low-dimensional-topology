/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticCyclicGeodesicPower
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGlobalProof
public import LowDimensionalTopology.Geometry.Teichmuller.UniformizedTeichmullerSelfGeodesic

/-! A periodic essential circle gives an orbit with bounded quadratic length. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


open Hyperbolic
open scoped unitInterval
namespace PeriodicQuadratic

variable {X : Type} [TopologicalSpace X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}

/-- Lift a periodic circle and retain its nontrivial full deck period.
The given lift of a return map normalizes that period up to a deck conjugation. -/
theorem exists_period_deck [ChartedSpace ℂ X] (hp : IsUniformization Γ p)
    (f : X ≃ₜ X) (F : ℍ ≃ₜ ℍ) (hF : ∀ z, p (F z) = f (p z))
    (c : EssentialSimpleCircle X)
    (hc : ((ContinuousMap.ofClass f).comp c.1).Homotopic c.1) :
    ∃ A B : deck p, A ≠ 1 ∧ F * A.val = B.val * A.val * B.val⁻¹ * F := by
  obtain ⟨M, hM, hcov⟩ := s30a_exists_covers hp (circleRepresentativeLoop c.1)
  let A : deck p := ⟨Homeomorph.smul M, funext (s30a_p_smul hp hM)⟩
  have hne : A ≠ 1 := by
    intro h
    let z := UpperHalfPlane.I
    have he : z = M • z := by
      change z = A • z
      rw [h, one_smul]
    exact essentialSimpleCircle_loop_not_null c
      ⟨p z, s30a_fh_bwd hp hM hcov (ContinuousMap.const I z) he _ (fun _ => rfl)⟩
  obtain ⟨a, ha, hl, he⟩ := hcov
  let b : C(I, ℍ) := ⟨fun t => a t, ha.comp_continuous continuous_subtype_val (fun t => t.2)⟩
  let d := (ContinuousMap.ofClass F).comp b
  have hd (t : I) : p (d t) =
      (circleRepresentativeLoop ((ContinuousMap.ofClass f).comp c.1)).2 t := by
    have hb : p (b t) = (circleRepresentativeLoop c.1).2 t :=
      (hl t t.2).trans (Path.extend_extends' _ t)
    exact (hF _).trans (congrArg f hb)
  obtain ⟨N, hN, hend⟩ := s30a_fh_fwd hp hM ⟨a, ha, hl, he⟩
    (circleRepresentativeLoop_homotopic hc.symm) d hd
  let B : deck p := ⟨Homeomorph.smul N, funext (s30a_p_smul hp hN)⟩
  refine ⟨A, B, hne, ?_⟩
  let D := B * A * B⁻¹
  have heq : (F * A.val) (b 0) = (D.val * F) (b 0) := by
    change F (M • a 0) = N • M • N⁻¹ • F (a 0)
    rw [← he, ← mul_smul, ← mul_smul]
    exact hend
  have hc' : p ∘ (F * A.val) = p ∘ (D.val * F) := by
    funext z
    change p (F (A • z)) = p (D • F z)
    rw [hF, deck.proj_smul A z, deck.proj_smul D (F z), hF]
  exact Homeomorph.ext (congrFun (hp.1.eq_of_comp_eq (F * A.val).continuous
    (D.val * F).continuous hc' (b 0) heq))


theorem lift_zpow (f : X ≃ₜ X) (F : ℍ ≃ₜ ℍ) (hF : ∀ z, p (F z) = f (p z))
    (j : ℤ) (z : ℍ) : p ((F ^ j) z) = (f ^ j) (p z) := by
  induction j using Int.induction_on generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add, zpow_add, zpow_one, zpow_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih, hF]
  | pred n ih =>
    have hi (z : ℍ) : p (F⁻¹ z) = f⁻¹ (p z) := by
      apply f.injective
      rw [← hF]
      simp
    rw [zpow_sub, zpow_sub, zpow_one, zpow_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih, hi]

def translate (f : X ≃ₜ X) (F : ℍ ≃ₜ ℍ) (hF : ∀ z, p (F z) = f (p z))
    (j : ℤ) (A : deck p) : deck p :=
  ⟨F ^ j * A.val * (F ^ j)⁻¹, by
    change p ∘ _ = p
    funext z
    change p ((F ^ j) (A • ((F ^ j)⁻¹ z))) = p z
    rw [lift_zpow f F hF, deck.proj_smul A _, ← lift_zpow f F hF]
    simp⟩

theorem translate_period (f : X ≃ₜ X) (F : ℍ ≃ₜ ℍ) (hF : ∀ z, p (F z) = f (p z))
    (n : ℕ) (A B : deck p) (he : F ^ n * A.val = B.val * A.val * B.val⁻¹ * F ^ n)
    (j : ℤ) :
    translate f F hF (j + n) A =
      translate f F hF j B * translate f F hF j A * (translate f F hF j B)⁻¹ := by
  apply Subtype.ext
  change F ^ (j + (n : ℤ)) * A.val * (F ^ (j + (n : ℤ)))⁻¹ =
    (F ^ j * B.val * (F ^ j)⁻¹) * (F ^ j * A.val * (F ^ j)⁻¹) *
      (F ^ j * B.val * (F ^ j)⁻¹)⁻¹
  rw [zpow_add, zpow_natCast, mul_assoc (F ^ j) (F ^ n) A.val, he]
  group

end PeriodicQuadratic

end LowDimensionalTopology.Geometry.Teichmuller
