module

public import LowDimensionalTopology.External.EllipticPdes.Regularity.Local.Evans
public import LowDimensionalTopology.Geometry.Quasiconformal.SmoothBeltramiEllipticMatrix
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The scalar regularity step for a Beltrami conjugate pair

The external interior-regularity theorem used below is due to Alejandro
Soto Franco, EllipticPDE, Apache-2.0; its copyright and license are retained
in the selected external proof files. The new argument supplies the actual
weak equation from a C1 conjugate pair, then identifies the resulting smooth
representative with the same original continuous scalar function.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

namespace LowDimensionalTopology.Geometry.Quasiconformal

local notation "PlaneCoordinates" => EuclideanSpace ℝ (Fin 2)

private theorem c1_scalar_hasWeakGrad {u : PlaneCoordinates → ℝ}
    (hu : ContDiff ℝ 1 u) : HasWeakGradOn univ u (fun i => partialD i u) := by
  intro φ hφ hφc _ i
  have hdu : Continuous (partialD i u) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ : Continuous (partialD i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcφ : HasCompactSupport (partialD i φ) :=
    hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  simp only [Measure.restrict_univ]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdu.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    ((hu.continuous.mul hdφ).integrable_of_hasCompactSupport hcφ.mul_left)
    ((hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => hu.differentiable one_ne_zero x)
    (fun x _ => hφ.differentiable (by simp) x)

private theorem continuous_scalar_memLp_compact {u : PlaneCoordinates → ℝ}
    (hu : Continuous u) {K : Set PlaneCoordinates} (hK : IsCompact K) :
    MemLp u 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := (hK.image hu.norm).bddAbove
  refine (memLp_const (max C 0) :
    MemLp (fun _ : PlaneCoordinates => max C 0) 2 (volume.restrict K)).mono'
      hu.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)

private theorem c1_conjugate_flux_weak_equation
    (P : SmoothOpOn 2 (univ : Set PlaneCoordinates))
    (hb : ∀ x i, P.b x i = 0) (hc : ∀ x, P.c x = 0)
    {u v : PlaneCoordinates → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hflux : ∀ x,
      (∑ i, P.a x i 0 * partialD i u x) = partialD 1 v x ∧
      (∑ i, P.a x i 1 * partialD i u x) = -partialD 0 v x) :
    LocalWeakSol univ P.a P.b P.c (fun _ => 0) u (fun i => partialD i u) := by
  intro φ hφ hφc _
  have hAc (i j : Fin 2) : Continuous (fun x => P.a x i j) :=
    (contDiffOn_univ.mp (P.contDiffOn i j)).continuous
  have hdu (i : Fin 2) : Continuous (partialD i u) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ (i : Fin 2) : Continuous (partialD i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφcs (i : Fin 2) : HasCompactSupport (partialD i φ) :=
    hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have hint (i j : Fin 2) : Integrable
      (fun x => P.a x i j * partialD i u x * partialD j φ x) :=
    (((hAc i j).mul (hdu i)).mul (hdφ j)).integrable_of_hasCompactSupport
      (hφcs j).mul_left
  have hcol₀ :
      (∫ x, P.a x 0 0 * partialD 0 u x * partialD 0 φ x) +
        (∫ x, P.a x 1 0 * partialD 1 u x * partialD 0 φ x) =
      ∫ x, partialD 1 v x * partialD 0 φ x := by
    rw [← integral_add (hint 0 0) (hint 1 0)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      have h := congrArg (fun r : ℝ => r * partialD 0 φ x) (hflux x).1
      simpa only [Fin.sum_univ_two, add_mul] using h
  have hcol₁ :
      (∫ x, P.a x 0 1 * partialD 0 u x * partialD 1 φ x) +
        (∫ x, P.a x 1 1 * partialD 1 u x * partialD 1 φ x) =
      -(∫ x, partialD 0 v x * partialD 1 φ x) := by
    rw [← integral_add (hint 0 1) (hint 1 1), ← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      have h := congrArg (fun r : ℝ => r * partialD 1 φ x) (hflux x).2
      simpa only [Fin.sum_univ_two, add_mul, neg_mul] using h
  have hcross : (∫ x, partialD 1 v x * partialD 0 φ x) =
      ∫ x, partialD 0 v x * partialD 1 φ x := by
    have h₀ := c1_scalar_hasWeakGrad hv (partialD 0 φ)
      (contDiff_partialD hφ 0) (hφcs 0) (subset_univ _) 1
    have h₁ := c1_scalar_hasWeakGrad hv (partialD 1 φ)
      (contDiff_partialD hφ 1) (hφcs 1) (subset_univ _) 0
    simp only [Measure.restrict_univ] at h₀ h₁
    rw [partialD_partialD_swap hφ 0 1] at h₀
    linarith
  simp only [Measure.restrict_univ, hb, hc, zero_mul, integral_zero,
    Finset.sum_const_zero, add_zero, Fin.sum_univ_two]
  linarith [hcol₀, hcol₁, hcross]

/-- A C1 scalar function with a C1 elliptic conjugate is itself C∞.
The weak equation is proved from the two actual flux identities. The
external theorem gives a smooth representative, and continuity identifies
it pointwise with the original scalar function. -/
theorem c1_elliptic_conjugate_contDiff
    (P : SmoothOpOn 2 (univ : Set PlaneCoordinates))
    (hb : ∀ x i, P.b x i = 0) (hc : ∀ x, P.c x = 0)
    {u v : PlaneCoordinates → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hflux : ∀ x,
      (∑ i, P.a x i 0 * partialD i u x) = partialD 1 v x ∧
      (∑ i, P.a x i 1 * partialD i u x) = -partialD 0 v x) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := by
  obtain ⟨u', hsmooth, heq⟩ := exists_contDiffOn_of_localWeakSol isOpen_univ P
    (contDiff_const.contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : PlaneCoordinates => (0 : ℝ)) univ)
    (fun K hK _ => continuous_scalar_memLp_compact hu.continuous hK)
    (fun i K hK _ => continuous_scalar_memLp_compact (u := partialD i u)
      ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const) hK)
    (c1_scalar_hasWeakGrad hu) (c1_conjugate_flux_weak_equation P hb hc hu hv hflux)
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u' := contDiffOn_univ.mp hsmooth
  have hpoint : u' = u := MeasureTheory.Measure.eq_of_ae_eq
    (by simpa only [Measure.restrict_univ] using heq) hsm.continuous hu.continuous
  rwa [hpoint] at hsm

end LowDimensionalTopology.Geometry.Quasiconformal
