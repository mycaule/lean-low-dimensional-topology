module

public import LowDimensionalTopology.Geometry.Hyperbolic.Trigonometry.TriangleCongruence

/-!
# Rigidity of hyperbolic isometries on an open set

Normalize two points and their images by actual determinant-one matrices.
Distances to these two probes determine height and squared real part. An
actual third point off the probe axis determines the remaining sign, so one
real fractional-linear isometry agrees on the entire original open set.
No local orientation or differentiability premise is used. A negative
matrix determinant is still allowed; analyticity must exclude it separately.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem exists_mem_open_re_ne {U : Set ℍ} (hU : IsOpen U) {a : ℍ} (ha : a ∈ U) :
    ∃ b ∈ U, b.re ≠ a.re := by
  have hopen : IsOpen (UpperHalfPlane.re '' U) := UpperHalfPlane.isOpenMap_re U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨a, ha, rfl⟩)
  have hmem : a.re + r / 2 ∈ UpperHalfPlane.re '' U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  obtain ⟨b, hb, hre⟩ := hmem
  refine ⟨b, hb, ?_⟩
  rw [hre]
  linarith

/-- Distances to two distinct points on the imaginary axis and a third point
off that axis determine an arbitrary point of the hyperbolic plane. -/
theorem equal_three_general_probe_distances {z w c : ℍ} {k : ℝ} (hk : 1 < k)
    (hc : c.re ≠ 0)
    (h₁ : dist z UpperHalfPlane.I = dist w UpperHalfPlane.I)
    (h₂ : dist z (metricProbe 0 k (lt_trans zero_lt_one hk)) =
      dist w (metricProbe 0 k (lt_trans zero_lt_one hk)))
    (h₃ : dist z c = dist w c) : z = w := by
  obtain ⟨hy, hx⟩ := equal_two_imaginary_probe_distances hk h₁ h₂
  have h := congrArg Real.cosh h₃
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', hy] at h
  have he := (div_left_inj₀ (by positivity : 2 * w.im * c.im ≠ 0)).mp h
  have hm : (z.re - w.re) * c.re = 0 := by nlinarith
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hc)
  · exact hy

private theorem eqOn_id_of_fix_general_probes {V : Set ℍ} {H : ℍ → ℍ}
    {c : ℍ} {k : ℝ} (hk : 1 < k) (hc : c.re ≠ 0)
    (hI : UpperHalfPlane.I ∈ V)
    (hP : metricProbe 0 k (lt_trans zero_lt_one hk) ∈ V) (hcV : c ∈ V)
    (hd : ∀ x ∈ V, ∀ y ∈ V, dist (H x) (H y) = dist x y)
    (hHI : H UpperHalfPlane.I = UpperHalfPlane.I)
    (hHP : H (metricProbe 0 k (lt_trans zero_lt_one hk)) =
      metricProbe 0 k (lt_trans zero_lt_one hk)) (hHc : H c = c) : EqOn H id V := by
  intro z hz
  change H z = z
  apply equal_three_general_probe_distances hk hc
  · simpa only [hHI] using hd z hz UpperHalfPlane.I hI
  · simpa only [hHP] using hd z hz (metricProbe 0 k (lt_trans zero_lt_one hk)) hP
  · simpa only [hHc] using hd z hz c hcV

/-- A distance-preserving map on a nonempty open part of the hyperbolic plane
is the restriction of one actual global real fractional-linear isometry.
The determinant may be negative; orientation is a separate assertion. -/
theorem exists_realGL_eqOn_of_dist_eq_on_open {U : Set ℍ} (hU : IsOpen U)
    (hne : U.Nonempty) (F : ℍ → ℍ)
    (hd : ∀ x ∈ U, ∀ y ∈ U, dist (F x) (F y) = dist x y) :
    ∃ g : GL (Fin 2) ℝ, ∀ x ∈ U, g • x = F x := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb, hre⟩ := exists_mem_open_re_ne hU ha
  have hab : a ≠ b := fun h => hre (congrArg UpperHalfPlane.re h.symm)
  have hFab : F a ≠ F b := by
    intro h
    have he := hd a ha b hb
    rw [h, dist_self] at he
    exact hab (dist_eq_zero.mp he.symm)
  obtain ⟨s, k, hk, hsa, hsb⟩ := exists_sl2_normalized_pair a b hab
  obtain ⟨t, l, hl, hta, htb⟩ := exists_sl2_normalized_pair (F a) (F b) hFab
  have hkl : k = l := by
    apply imaginary_probes_parameter_eq hk hl
    have he : dist (s • a) (s • b) = dist (t • F a) (t • F b) := by
      rw [(isometry_smul ℍ s).dist_eq, (isometry_smul ℍ t).dist_eq]
      exact (hd a ha b hb).symm
    simpa only [hsa, hsb, hta, htb] using he
  subst l
  let V : Set ℍ := (Homeomorph.smul s : ℍ ≃ₜ ℍ) '' U
  have hV : IsOpen V := (Homeomorph.smul s : ℍ ≃ₜ ℍ).isOpenMap U hU
  have hI : UpperHalfPlane.I ∈ V := ⟨a, ha, hsa⟩
  have hP : metricProbe 0 k (lt_trans zero_lt_one hk) ∈ V := ⟨b, hb, hsb⟩
  let H : ℍ → ℍ := fun z => t • F (s⁻¹ • z)
  have hHI : H UpperHalfPlane.I = UpperHalfPlane.I := by
    have hi : s⁻¹ • UpperHalfPlane.I = a := by rw [← hsa, inv_smul_smul]
    dsimp only [H]
    rw [hi, hta]
  have hHP : H (metricProbe 0 k (lt_trans zero_lt_one hk)) =
      metricProbe 0 k (lt_trans zero_lt_one hk) := by
    have hi : s⁻¹ • metricProbe 0 k (lt_trans zero_lt_one hk) = b := by
      rw [← hsb, inv_smul_smul]
    dsimp only [H]
    rw [hi, htb]
  have hHd : ∀ x ∈ V, ∀ y ∈ V, dist (H x) (H y) = dist x y := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change dist (t • F (s⁻¹ • (s • x))) (t • F (s⁻¹ • (s • y))) =
      dist (s • x) (s • y)
    rw [inv_smul_smul, inv_smul_smul, (isometry_smul ℍ t).dist_eq,
      (isometry_smul ℍ s).dist_eq]
    exact hd x hx y hy
  obtain ⟨c, hcV, hc⟩ := exists_mem_open_re_ne hV hI
  have hc0 : c.re ≠ 0 := by simpa using hc
  have h₁ : dist (H c) UpperHalfPlane.I = dist c UpperHalfPlane.I := by
    simpa only [hHI] using hHd c hcV UpperHalfPlane.I hI
  have h₂ : dist (H c) (metricProbe 0 k (lt_trans zero_lt_one hk)) =
      dist c (metricProbe 0 k (lt_trans zero_lt_one hk)) := by
    simpa only [hHP] using hHd c hcV (metricProbe 0 k (lt_trans zero_lt_one hk)) hP
  obtain ⟨hy, hx⟩ := equal_two_imaginary_probe_distances hk h₁ h₂
  have hor : H c = c ∨ UpperHalfPlane.J • H c = c := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hx with h | h
    · exact Or.inl (UpperHalfPlane.ext (Complex.ext h hy))
    · right
      apply UpperHalfPlane.ext
      apply Complex.ext
      · rw [UpperHalfPlane.coe_J_smul]
        change -(H c).re = c.re
        linarith
      · rw [UpperHalfPlane.coe_J_smul]
        simpa only [Complex.neg_im, Complex.conj_im, neg_neg, UpperHalfPlane.coe_im] using hy
  let s' := Matrix.SpecialLinearGroup.mapGL ℝ s
  let t' := Matrix.SpecialLinearGroup.mapGL ℝ t
  rcases hor with hor | hor
  · have hfix := eqOn_id_of_fix_general_probes hk hc0 hI hP hcV hHd hHI hHP hor
    refine ⟨t'⁻¹ * s', ?_⟩
    intro x hxU
    rw [mul_smul, inv_smul_eq_iff]
    change s • x = t • F x
    have he := hfix (show s • x ∈ V from ⟨x, hxU, rfl⟩)
    simpa only [H, inv_smul_smul, id_eq] using he.symm
  · have hJd : ∀ x ∈ V, ∀ y ∈ V,
        dist (UpperHalfPlane.J • H x) (UpperHalfPlane.J • H y) = dist x y := by
      intro x hxV y hyV
      rw [(realGL_isometry UpperHalfPlane.J).dist_eq]
      exact hHd x hxV y hyV
    have hJI : UpperHalfPlane.J • H UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [hHI]
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_J_smul]
      apply Complex.ext <;> norm_num
    have hJP : UpperHalfPlane.J • H (metricProbe 0 k (lt_trans zero_lt_one hk)) =
        metricProbe 0 k (lt_trans zero_lt_one hk) := by
      rw [hHP]
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_J_smul]
      apply Complex.ext <;> simp [metricProbe]
    have hfix := eqOn_id_of_fix_general_probes hk hc0 hI hP hcV hJd hJI hJP hor
    refine ⟨(UpperHalfPlane.J * t')⁻¹ * s', ?_⟩
    intro x hxU
    rw [mul_smul, inv_smul_eq_iff, mul_smul]
    change s • x = UpperHalfPlane.J • (t • F x)
    have he := hfix (show s • x ∈ V from ⟨x, hxU, rfl⟩)
    simpa only [H, inv_smul_smul, id_eq] using he.symm

end LowDimensionalTopology.Geometry.Hyperbolic
