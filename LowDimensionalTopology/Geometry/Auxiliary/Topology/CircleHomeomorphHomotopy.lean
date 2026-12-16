module

public import LowDimensionalTopology.External.LiZhongQC.DouadyEarle.Extension
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleFreeClasses

/-!
# Free homotopy of homeomorphisms of the unit circle

The degree argument reuses the vendored Douady–Earle library's `CircleLift`
lemmas, with its existing Apache-2.0 license and provenance. A periodic real
function descends through the actual circle exponential. Applying this to the
difference of two lifts gives an explicit free homotopy.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

open Function
open LowDimensionalTopology.Geometry.Surfaces

private theorem circleHomeomorph_unitDegree_lift (e : Circle ≃ₜ Circle) :
    ∃ (F : C(ℝ, ℝ)) (d : ℤ), (d = 1 ∨ d = -1) ∧
      (∀ x : ℝ, Circle.exp (F x) = e (Circle.exp x)) ∧
      ∀ x : ℝ, F (x + 2 * Real.pi) = F x + d * (2 * Real.pi) := by
  obtain ⟨h, hc, hlift⟩ := CircleLift.exists_continuous_lift e e.continuous
  obtain ⟨d, hd0⟩ := CircleLift.exists_deg hlift 0
  have hper : ∀ x : ℝ, h (x + 2 * Real.pi) = h x + d * (2 * Real.pi) := by
    intro x
    obtain ⟨m, hm⟩ := CircleLift.exists_deg hlift x
    rw [CircleLift.deg_unique hc (CircleLift.exists_deg hlift) hm hd0] at hm
    exact hm
  have hdne : d ≠ 0 := CircleLift.deg_ne_zero e.injective hc hlift hper
  have hinj : Injective h := CircleLift.injective_lift e.injective hlift hdne hper
  have hunit : d = 1 ∨ d = -1 := by
    rcases CircleLift.strictMono_or_strictAnti hc hinj with hmono | hanti
    · exact Or.inl (CircleLift.deg_eq_one e.injective hlift hc hmono hper)
    · let ψ : Circle → Circle := fun z => (e z)⁻¹
      have hψinj : Injective ψ := by
        intro a b hab
        exact e.injective (by simpa [ψ] using hab)
      have hψlift : ∀ x : ℝ, Circle.exp (-h x) = ψ (Circle.exp x) := by
        intro x
        simp only [Circle.exp_neg, hlift, ψ]
      have hnegmono : StrictMono (fun x => -h x) := fun x y hxy => by
        simpa using hanti hxy
      have hnegper : ∀ x : ℝ,
          -h (x + 2 * Real.pi) = -h x + ((-d : ℤ) : ℝ) * (2 * Real.pi) := by
        intro x
        rw [hper]
        push_cast
        ring
      have hneg := CircleLift.deg_eq_one hψinj hψlift hc.neg hnegmono hnegper
      right
      omega
  exact ⟨⟨h, hc⟩, d, hunit, hlift, hper⟩

private theorem circle_periodic_descend (D : C(ℝ, ℝ))
    (hperiodic : Periodic D (2 * Real.pi)) :
    ∃ d : C(Circle, ℝ), ∀ x : ℝ, d (Circle.exp x) = D x := by
  let d : Circle → ℝ := fun z => D (Complex.arg (z : ℂ))
  have hd (x : ℝ) : d (Circle.exp x) = D x := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp x))
    change D (Complex.arg (Circle.exp x : ℂ)) = D x
    rw [hk]
    exact hperiodic.int_mul k x
  have hdc : Continuous d := by
    apply (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.mpr
    have heq : d ∘ Circle.exp = D := funext hd
    rw [heq]
    exact D.continuous
  exact ⟨⟨d, hdc⟩, hd⟩

private theorem circle_homotopic_of_periodic_lift_difference
    (f g : C(Circle, Circle)) (F G : C(ℝ, ℝ))
    (hF : ∀ x : ℝ, Circle.exp (F x) = f (Circle.exp x))
    (hG : ∀ x : ℝ, Circle.exp (G x) = g (Circle.exp x))
    (hperiodic : Periodic (fun x => F x - G x) (2 * Real.pi)) :
    f.Homotopic g := by
  obtain ⟨d, hd⟩ := circle_periodic_descend
    (⟨fun x => F x - G x, F.continuous.sub G.continuous⟩ : C(ℝ, ℝ)) hperiodic
  have hfactor (z : Circle) : Circle.exp (d z) * g z = f z := by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    rw [hd]
    change Circle.exp (F x - G x) * g (Circle.exp x) = f (Circle.exp x)
    rw [Circle.exp_sub, hF, hG, div_mul_cancel]
  refine ⟨{
    toFun := fun v => Circle.exp ((1 - (v.1 : ℝ)) * d v.2) * g v.2
    continuous_toFun :=
      (Circle.exp.continuous.comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (d.continuous.comp continuous_snd))).mul (g.continuous.comp continuous_snd)
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro z
    simpa using hfactor z
  · intro z
    simp

/-- An actual unit-circle homeomorphism is freely homotopic to the identity
or to inversion of the circle parameter. -/
theorem circleHomeomorph_homotopic_id_or_reversal (e : Circle ≃ₜ Circle) :
    ContinuousMap.Homotopic (ContinuousMap.ofClass e) (ContinuousMap.id Circle) ∨
      ContinuousMap.Homotopic (ContinuousMap.ofClass e) circleReversal := by
  obtain ⟨F, d, hunit, hF, hper⟩ := circleHomeomorph_unitDegree_lift e
  rcases hunit with rfl | rfl
  · left
    apply circle_homotopic_of_periodic_lift_difference
      (ContinuousMap.ofClass e) (ContinuousMap.id Circle) F (ContinuousMap.id ℝ) hF
      (fun _ => rfl)
    intro x
    change F (x + 2 * Real.pi) - (x + 2 * Real.pi) = F x - x
    rw [hper]
    norm_num
  · right
    apply circle_homotopic_of_periodic_lift_difference
      (ContinuousMap.ofClass e) circleReversal F ⟨fun x => -x, continuous_neg⟩ hF
      (fun _ => by simp [circleReversal])
    intro x
    change F (x + 2 * Real.pi) - -(x + 2 * Real.pi) = F x - -x
    rw [hper]
    norm_num
    ring

/-- The circle homeomorphism dichotomy with the existing actual-circle and
free-homotopy conventions. -/
theorem circleHomeomorphHomotopyDichotomy :
    ∀ e : Circle ≃ₜ Circle,
      ContinuousMap.Homotopic (ContinuousMap.ofClass e) (ContinuousMap.id Circle) ∨
        ContinuousMap.Homotopic (ContinuousMap.ofClass e) circleReversal :=
  circleHomeomorph_homotopic_id_or_reversal

end LowDimensionalTopology.Geometry.Auxiliary.Topology
