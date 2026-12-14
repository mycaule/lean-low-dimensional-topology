module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingLocalWinding
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalPositiveDehnTwist

/-! The actual full-turn shear in transverse-then-angular coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric
open scoped Real

namespace LowDimensionalTopology.Geometry.Surfaces
open Auxiliary.Analysis LiZhongQC

/-- The literal full turn in the complex coordinate `t + θ * I`. -/
def originalAnnularFullTurnPlane (z : ℂ) : ℂ :=
  z + ((2 * π * z.re : ℝ) : ℂ) * I

@[simp] theorem originalAnnularFullTurnPlane_re (z : ℂ) :
    (originalAnnularFullTurnPlane z).re = z.re := by
  simp [originalAnnularFullTurnPlane]

@[simp] theorem originalAnnularFullTurnPlane_im (z : ℂ) :
    (originalAnnularFullTurnPlane z).im = z.im + 2 * π * z.re := by
  simp [originalAnnularFullTurnPlane]

theorem originalAnnularFullTurnPlane_continuous : Continuous originalAnnularFullTurnPlane := by
  unfold originalAnnularFullTurnPlane
  fun_prop

theorem originalAnnularFullTurnPlane_injective :
    Function.Injective originalAnnularFullTurnPlane := by
  intro z w he
  have hr : z.re = w.re := by simpa using congrArg Complex.re he
  have hi : z.im = w.im := by
    have h := congrArg Complex.im he
    simp only [originalAnnularFullTurnPlane_im, hr] at h
    exact add_right_cancel h
  exact Complex.ext hr hi

/-- The explicit shear has local winding one at every point. Its elementary
linear homotopy consists of injective shears throughout. -/
theorem originalAnnularFullTurnPlane_positiveLocalWinding (p : ℂ) :
    HasPositiveLocalWindingAt originalAnnularFullTurnPlane p := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro ρ hρ _hρ1 N hNc hNe
  let z : ℝ → ℂ := fun t => ρ * Complex.exp (2 * π * I * t)
  let H : ℝ → ℝ → ℂ := fun s t => z t + ((s * 2 * π * (z t).re : ℝ) : ℂ) * I
  have hHc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc 0 1) := by
    dsimp [H, z]
    fun_prop
  have hzper : z 1 = z 0 := by simp [z]
  have hHper (s : ℝ) : H s 1 = H s 0 := by simp only [H, hzper]
  have hHne (s t : ℝ) : H s t ≠ 0 := by
    intro he
    have hr : (z t).re = 0 := by
      simpa only [H, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
        mul_zero, zero_mul, sub_zero, add_zero] using congrArg Complex.re he
    have hz : z t = 0 := by
      simpa only [H, hr, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] using he
    exact (mul_ne_zero (by exact_mod_cast hρ.ne' : (ρ : ℂ) ≠ 0)
      (Complex.exp_ne_zero _)) hz
  have hdiff (t : ℝ) : originalAnnularFullTurnPlane (p + z t) -
      originalAnnularFullTurnPlane p = H 1 t := by
    simp only [originalAnnularFullTurnPlane, H, Complex.add_re, one_mul]
    push_cast
    ring
  let M : ℝ → ℂ := fun t => (Real.log ρ : ℂ) + 2 * π * I * t
  have hMc : ContinuousOn M (Icc 0 1) := by dsimp [M]; fun_prop
  have hMe (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      Complex.exp (M t) = H 0 t - 0 := by
    simp only [M, H, z, zero_mul, Complex.ofReal_zero, add_zero, sub_zero,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
  have hNe' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Complex.exp (N t) = H 1 t - 0 := by
    rw [sub_zero, ← hdiff]
    exact hNe t ht
  have hchange := lift_change_eq_of_homotopy hHc (fun s _ => hHper s)
    (fun s _ t _ => hHne s t) hMc hNc hMe hNe'
  calc
    N 1 - N 0 = M 1 - M 0 := hchange.symm
    _ = 2 * π * I := by simp [M]

/-- The full-turn shear preserves every positively ordered quadrilateral in
any open subset of its actual plane coordinates. -/
theorem originalAnnularFullTurnPlane_sensePreserving (D : Set ℂ) (hD : IsOpen D) :
    IsSensePreserving originalAnnularFullTurnPlane D :=
  isSensePreserving_of_positiveLocalWinding hD
    originalAnnularFullTurnPlane_continuous.continuousOn
    originalAnnularFullTurnPlane_injective.injOn
    (fun p _ => originalAnnularFullTurnPlane_positiveLocalWinding p)

/-- In the same annular embedding, including the two boundary levels, the
literal ambient full turn has precisely this plane shear formula. -/
theorem dehnAmbientHomeomorph_originalAnnularCoordinatePlane
    {X : Type} [TopologicalSpace X] (e : Circle × unitInterval → X)
    (he : Topology.IsClosedEmbedding e)
    (hopen : IsOpen (e '' {p : Circle × unitInterval |
      0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})) (z : ℂ) (hz : z.re ∈ Icc (0 : ℝ) 1) :
    dehnAmbientHomeomorph e he hopen (originalAnnularCoordinatePlane e z) =
      originalAnnularCoordinatePlane e (originalAnnularFullTurnPlane z) := by
  unfold originalAnnularCoordinatePlane
  rw [dehnAmbientHomeomorph_apply_image, originalAnnularFullTurnPlane_re,
    originalAnnularFullTurnPlane_im, Set.projIcc_of_mem zero_le_one hz]
  simp only [Circle.exp_add]

end LowDimensionalTopology.Geometry.Surfaces
