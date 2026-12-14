module
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AxisSideOrientation
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.Transversals
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Displacement.FullDisplacementDetermination
/-! A genuine nonempty preconnected region avoiding an invariant axis lies
on a single physical side. If the actual negative real action preserves this
same region, its axis parameter is reversed. The reversal is transported to
any actual unit-speed parametrization of that same complete line. No side,
clock direction, or phase certificate is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Complex
open scoped UpperHalfPlane ComplexConjugate
namespace LowDimensionalTopology.Geometry.Hyperbolic

theorem negative_realGL_vertical_axis_reversal_of_sign_product (g : GL (Fin 2) ℝ)
    (hneg : g.val.det < 0)
    (h1 : (g • metricProbe 0 1 (by norm_num)).re = 0)
    (h2 : (g • metricProbe 0 2 (by norm_num)).re = 0)
    (z : ℍ) (hz : 0 < z.re * (g • z).re) :
    ∃ c : ℝ, ∀ t : ℝ, g • imaginaryAxisParam t = imaginaryAxisParam (c - t) := by
  rcases negative_realGL_vertical_axis_normal_forms g hneg h1 h2 with
    ⟨k, hk, hform⟩ | ⟨k, hk, hform⟩
  · refine ⟨Real.log k, ?_⟩
    intro t
    apply UpperHalfPlane.ext
    rw [hform]
    apply Complex.ext
    · simp [imaginaryAxisParam, Complex.div_re]
    · simp [imaginaryAxisParam, Complex.div_im, Complex.normSq_apply,
        Real.exp_sub, Real.exp_log hk]
      field_simp
  · have he := congrArg Complex.re (hform z)
    have hcalc : (g • z).re = -k * z.re := by simpa [UpperHalfPlane.coe_re] using he
    rw [hcalc] at hz
    nlinarith [sq_nonneg z.re]

theorem negative_realGL_vertical_axis_reversal_of_preconnected_region
    (g : GL (Fin 2) ℝ) (hneg : g.val.det < 0)
    (h1 : (g • metricProbe 0 1 (by norm_num)).re = 0)
    (h2 : (g • metricProbe 0 2 (by norm_num)).re = 0)
    (V : Set ℍ) (hV : IsPreconnected V) (hne : V.Nonempty)
    (hoff : ∀ z ∈ V, z.re ≠ 0) (himage : (g • ·) '' V = V) :
    ∃ c : ℝ, ∀ t : ℝ, g • imaginaryAxisParam t = imaginaryAxisParam (c - t) := by
  have hpos : IsOpen {z : ℍ | 0 < z.re} := isOpen_lt continuous_const UpperHalfPlane.continuous_re
  have hnegside : IsOpen {z : ℍ | z.re < 0} := isOpen_lt UpperHalfPlane.continuous_re continuous_const
  have hdisj : Disjoint {z : ℍ | 0 < z.re} {z : ℍ | z.re < 0} := by
    apply Set.disjoint_left.mpr
    intro z hz hzn
    exact lt_asymm (show 0 < z.re from hz) (show z.re < 0 from hzn)
  have hsub : V ⊆ {z : ℍ | 0 < z.re} ∪ {z : ℍ | z.re < 0} := by
    intro z hz
    rcases lt_or_gt_of_ne (hoff z hz) with h | h
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨z,hz⟩ := hne
  have hgz : g • z ∈ V := himage ▸ mem_image_of_mem (g • ·) hz
  apply negative_realGL_vertical_axis_reversal_of_sign_product g hneg h1 h2 z
  rcases hV.subset_or_subset hpos hnegside hdisj hsub with h | h
  · exact mul_pos (h hz) (h hgz)
  · exact mul_pos_of_neg_of_neg (h hz) (h hgz)


theorem negative_realGL_axis_reversal_of_preconnected_region
    (g : GL (Fin 2) ℝ) (hneg : g.val.det < 0) (L : HalfPlaneLine)
    (hL : L.realGLMap g = L)
    (V : Set ℍ) (hV : IsPreconnected V) (hne : V.Nonempty)
    (hoff : Disjoint V L.carrier) (himage : (g • ·) '' V = V) :
    ∃ (n : GL (Fin 2) ℝ) (c : ℝ), 0 < n.val.det ∧
      range (normalizerGeodesic n) = L.carrier ∧
      ∀ t : ℝ, g • normalizerGeodesic n t = normalizerGeodesic n (c - t) := by
  obtain ⟨n, hn, hnorm⟩ := L.exists_normalizer
  let G : GL (Fin 2) ℝ := n * g * n⁻¹
  have hGneg : G.val.det < 0 := by
    change Matrix.det (n.val * g.val * n⁻¹.val) < 0
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn hneg) (gl_pos_inverse n hn)
  have hpres {z : ℍ} (hz : z ∈ L.carrier) : g • z ∈ L.carrier := by
    have h := mem_image_of_mem (g • ·) hz
    rw [← L.realGLMap_carrier g, hL] at h
    exact h
  have haxis (p : ℍ) (hp : p.re = 0) : (G • p).re = 0 := by
    have hnp : n⁻¹ • p ∈ L.carrier := by
      rw [hnorm]
      change (n • (n⁻¹ • p)).re = 0
      simpa only [smul_inv_smul] using hp
    have h := hpres hnp
    rw [hnorm] at h
    change (n • (g • (n⁻¹ • p))).re = 0 at h
    simpa only [G, mul_smul] using h
  let E : ℍ ≃ₜ ℍ := (hGLIsometry n).toHomeomorph
  let W : Set ℍ := E '' V
  have hW : IsPreconnected W := hV.image E E.continuous.continuousOn
  have hWne : W.Nonempty := hne.image E
  have hWoff (z : ℍ) (hz : z ∈ W) : z.re ≠ 0 := by
    obtain ⟨v, hv, rfl⟩ := hz
    intro hz0
    have hvL : v ∈ L.carrier := by
      rw [hnorm]
      change (n • v).re = 0 at hz0
      exact hz0
    exact disjoint_left.mp hoff hv hvL
  have hWimage : (G • ·) '' W = W := by
    change (G • ·) '' (E '' V) = E '' V
    rw [image_image]
    have he : (fun x : ℍ => G • E x) = fun x => E (g • x) := by
      funext x
      change (n * g * n⁻¹) • (n • x) = n • (g • x)
      simp only [mul_smul, inv_smul_smul]
    rw [he, ← image_image, himage]
  obtain ⟨c, hc⟩ := negative_realGL_vertical_axis_reversal_of_preconnected_region
    G hGneg (haxis _ (by norm_num [metricProbe]))
      (haxis _ (by norm_num [metricProbe])) W hW hWne hWoff hWimage
  refine ⟨n, c, hn, (range_normalizerGeodesic n).trans hnorm.symm, ?_⟩
  intro t
  have h := congrArg (fun z : ℍ => n⁻¹ • z) (hc t)
  change g • (n⁻¹ • imaginaryAxisParam t) = n⁻¹ • imaginaryAxisParam (c - t)
  simpa only [G, mul_smul, inv_smul_smul] using h


theorem real_isometry_affine_cases (f : ℝ → ℝ) (hf : Isometry f) :
    (∀ t, f t = f 0 + t) ∨ (∀ t, f t = f 0 - t) := by
  have hsq (s t : ℝ) : (f s - f t) ^ 2 = (s - t) ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) (hf.dist_eq s t)
    simpa only [Real.dist_eq, sq_abs] using h
  have h01 := hsq 1 0
  have hz : (f 1 - f 0 - 1) * (f 1 - f 0 + 1) = 0 := by nlinarith only [h01]
  rcases mul_eq_zero.mp hz with h | h
  · left
    have he : f 1 = f 0 + 1 := by linarith
    intro t
    have h0 := hsq t 0
    have h1 := hsq t 1
    rw [he] at h1
    nlinarith only [h0, h1]
  · right
    have he : f 1 = f 0 - 1 := by linarith
    intro t
    have h0 := hsq t 0
    have h1 := hsq t 1
    rw [he] at h1
    nlinarith only [h0, h1]

theorem negative_realGL_geodesic_reversal_of_preconnected_region
    (g : GL (Fin 2) ℝ) (hneg : g.val.det < 0) (L : HalfPlaneLine)
    (hL : L.realGLMap g = L)
    (V : Set ℍ) (hV : IsPreconnected V) (hne : V.Nonempty)
    (hoff : Disjoint V L.carrier) (himage : (g • ·) '' V = V)
    (γ : ℝ → ℍ) (hγ : Isometry γ) (hγL : range γ = L.carrier) :
    ∃ c : ℝ, ∀ t : ℝ, g • γ t = γ (c - t) := by
  obtain ⟨n, c, hn, hnL, hrev⟩ :=
    negative_realGL_axis_reversal_of_preconnected_region g hneg L hL V hV hne hoff himage
  let f : ℝ → ℝ := fun t => Real.log (n • γ t).im
  have hγpoint (t : ℝ) : normalizerGeodesic n (f t) = γ t := by
    have hmem : γ t ∈ range (normalizerGeodesic n) := by rw [hnL, ← hγL]; exact mem_range_self t
    obtain ⟨s, hs⟩ := hmem
    dsimp only [f]
    rw [← hs]
    change normalizerGeodesic n (Real.log (n • (n⁻¹ • imaginaryAxisParam s)).im) = _
    simp only [smul_inv_smul, imaginaryAxisParam, UpperHalfPlane.mk_im, Real.log_exp]
  have hf : Isometry f := Isometry.of_dist_eq (fun s t => by
    rw [← (normalizerGeodesic_isometry n hn).dist_eq, hγpoint, hγpoint, hγ.dist_eq])
  rcases real_isometry_affine_cases f hf with h | h
  · refine ⟨c - 2 * f 0, ?_⟩
    intro t
    rw [← hγpoint t, hrev, ← hγpoint (c - 2 * f 0 - t)]
    congr 1
    rw [h t, h (c - 2 * f 0 - t)]
    ring
  · refine ⟨2 * f 0 - c, ?_⟩
    intro t
    rw [← hγpoint t, hrev, ← hγpoint (2 * f 0 - c - t)]
    congr 1
    rw [h t, h (2 * f 0 - c - t)]
    ring

end LowDimensionalTopology.Geometry.Hyperbolic
