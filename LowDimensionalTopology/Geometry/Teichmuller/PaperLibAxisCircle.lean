/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses The PaperLib contributors' actual hyperbolic axes, circle descent and
covering theorems from google-deepmind/formal-papers, commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
The full-period construction uses PaperLibAxisPeriod, which records its
adaptation of the upstream least-translation proof.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibAxisPeriod
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsCurves
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.HyperbolicCover
public import LowDimensionalTopology.External.PaperLib.LowDimTopology.MappingClassGroup.SimpleCurveIntersection

/-! # A simple axis gives an actual essential circle with its full period

Simplicity of the axis alone does not assert that the supplied group element
is primitive. We first take the proved least positive geometric period, then
prove injectivity of the descended circle and retain its real covering lift.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology UpperHalfPlane TauCeti.UpperHalfPlane
open Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller.PaperLibAxis
open Surfaces

theorem exists_exp_two_pi (u : Circle) : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = u := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  refine ⟨θ / (2 * Real.pi), ?_⟩
  congr 1
  exact mul_div_cancel₀ θ (by positivity : (2 * Real.pi : ℝ) ≠ 0)

theorem integer_equivariance {G E : Type*} [Group G] [MulAction G E]
    {F : ℝ → E} {a : G} (hper : ∀ t : ℝ, F (t + 1) = a • F t)
    (n : ℤ) (t : ℝ) : a ^ n • F t = F (t + (n : ℝ)) := by
  have hstep (s : ℝ) : a • F s = F (s + 1) := (hper s).symm
  have hinv (s : ℝ) : a⁻¹ • F s = F (s - 1) := by
    rw [inv_smul_eq_iff, hstep, sub_add_cancel]
  induction n using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, mul_smul, hstep, ih]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, mul_smul, hinv, ih]
    congr 1
    push_cast
    ring

theorem projection_smul {g : ℕ} (hg : 2 ≤ g)
    (a : hyperbolicSurfaceGroup hg) (z : ℍ) :
    hyperbolicSurfaceProj hg (a • z) = hyperbolicSurfaceProj hg z :=
  Quotient.sound ⟨a, rfl⟩

/-- Every actual simple axis on the standard closed quotient is represented
by a once-traversed essential circle. Its retained lift has the full primitive
deck period, whose geometric axis is exactly the input axis. -/
theorem exists_essential_circle_of_simple_axis {g : ℕ} (hg : 2 ≤ g)
    {a : hyperbolicSurfaceGroup hg} (ha : a ≠ 1)
    (hs : IsSimpleAxis (hyperbolicSurfaceGroup hg) (isHyperbolic_hyperbolicSurfaceGroup hg ha)) :
    ∃ (c : EssentialSimpleCircle (HyperbolicSurface hg))
      (δ : hyperbolicSurfaceGroup hg) (F : C(ℝ, ℍ)) (hδ : δ ≠ 1),
      (∀ t : ℝ, hyperbolicSurfaceProj hg (F t) = c.val (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, F (t + 1) = δ • F t) ∧
      range (geodesicLine (hyperbolicAxis (isHyperbolic_hyperbolicSurfaceGroup hg hδ))) =
        range (geodesicLine (hyperbolicAxis (isHyperbolic_hyperbolicSurfaceGroup hg ha))) := by
  let hh := isHyperbolic_hyperbolicSurfaceGroup hg ha
  let h := hyperbolicAxis hh
  obtain ⟨δ, T, hδmem, hδne, hT, hδeq, hgen⟩ :=
    exists_full_positive_period (hyperbolicSurfaceGroup hg) a.2 hh
  let δ' : hyperbolicSurfaceGroup hg := ⟨δ, hδmem⟩
  have hδ' : δ' ≠ 1 := fun he => hδne (congrArg Subtype.val he)
  let F : C(ℝ, ℍ) := ⟨fun t => geodesicLine h (t * T),
    (isometry_geodesicLine h).continuous.comp (continuous_id.mul continuous_const)⟩
  have hFper (t : ℝ) : F (t + 1) = δ' • F t := by
    change geodesicLine h ((t + 1) * T) = δ • geodesicLine h (t * T)
    rw [hδeq, mul_smul, mul_smul, smul_geodesicLine, inv_mul_cancel,
      smul_geodesicLine, mul_one, smul_geodesicLine, geodesicLine_mul_dilation]
    congr 1
    ring
  have hpper (t : ℝ) : hyperbolicSurfaceProj hg (F (t + 1)) =
      hyperbolicSurfaceProj hg (F t) := by rw [hFper, projection_smul]
  let f : C(Circle, HyperbolicSurface hg) := TopologicalSpace.descendPeriodicCircle
    (hyperbolicSurfaceProj hg ∘ F)
    ((hyperbolicSurfaceProj_isQuotientCoveringMap hg).continuous.comp F.continuous) hpper
  have hfexp (t : ℝ) : f (Circle.exp (2 * Real.pi * t)) = hyperbolicSurfaceProj hg (F t) :=
    TopologicalSpace.descendPeriodicCircle_apply_exp _ _ _ t
  have hFinj : Function.Injective F := by
    intro s t he
    exact mul_right_cancel₀ hT.ne' ((geodesicLine_injective h) he)
  have hinj : Function.Injective f := by
    intro u v huv
    obtain ⟨s, rfl⟩ := exists_exp_two_pi u
    obtain ⟨t, rfl⟩ := exists_exp_two_pi v
    rw [hfexp, hfexp] at huv
    obtain ⟨γ, hγ⟩ := Quotient.eq''.mp huv
    have hmeet : ((γ : PSL(2, ℝ)) • range (geodesicLine h) ∩
        range (geodesicLine h)).Nonempty :=
      ⟨F s, ⟨F t, ⟨t * T, rfl⟩, hγ⟩, ⟨s * T, rfl⟩⟩
    have hstab : (γ : PSL(2, ℝ)) ∈ lineStabilizer (hyperbolicSurfaceGroup hg) h := by
      refine ⟨γ.2, ?_⟩
      rcases (isSimpleAxis_iff _ hh).mp hs γ γ.2 with he | hd
      · exact he
      · exact False.elim ((Set.disjoint_iff_inter_eq_empty.mp hd) ▸ hmeet |>.ne_empty rfl)
    rw [hgen] at hstab
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hstab
    have hγpow : δ' ^ n = γ := Subtype.ext (by simpa using hn)
    have hst : t + (n : ℝ) = s := hFinj (by
      rw [← integer_equivariance hFper n t, hγpow]
      exact hγ)
    apply TopologicalSpace.circleExp2Pi_eq_iff.mpr
    exact ⟨n, hst.symm⟩
  have hessential : ¬ f.Nullhomotopic := by
    rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨γ, hγ⟩ := paperLib_circle_homotopy_deck_conjugacy hg
      (c := F) (d := ContinuousMap.const ℝ z) (A := δ') (B := 1)
      (fun t => (hfexp t).symm) (fun _ => rfl) hFper (fun _ => by simp) hx
    apply hδ'
    simpa [mul_assoc] using congrArg (fun a : hyperbolicSurfaceGroup hg => a * γ⁻¹) hγ
  have hδS : δ ∈ lineStabilizer (hyperbolicSurfaceGroup hg) h := by
    rw [hgen]
    exact Subgroup.mem_zpowers δ
  exact ⟨⟨f, hinj, hessential⟩, δ', F, hδ', fun t => (hfexp t).symm, hFper,
    (range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq
      (isHyperbolic_hyperbolicSurfaceGroup hg hδ') hδS.2).symm⟩

end LowDimensionalTopology.Geometry.Teichmuller.PaperLibAxis
