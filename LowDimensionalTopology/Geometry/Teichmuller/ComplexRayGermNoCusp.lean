/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.RegularQuadraticArcRestriction
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Two disjoint embedded initial arcs cannot have the same actual ray
germ. Their nonzero endpoint derivatives determine the corresponding
positive ray direction, excluding a cuspidal join. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Complex
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- The nonzero derivative of an actual positive-ray germ points in its
positive direction, even for an arbitrary nonuniform original parameter. -/
theorem initial_ray_derivative_positive
    {f : ℝ → ℂ} {d v : ℂ}
    (hf : HasDerivWithinAt f d (Icc (0 : ℝ) 1) 0) (hf0 : f 0 = 0)
    (hd : d ≠ 0) (hv : ‖v‖ = 1)
    (hray : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ f t = (ρ : ℂ) * v) :
    ∃ k : ℝ, 0 < k ∧ d = (k : ℂ) * v := by
  have hvne : v ≠ 0 := by intro h; simp [h] at hv
  have hslope : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioc 0 1)).mp
      (hf.mono Ioc_subset_Icc_self)
    simpa only [nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] using h
  have hquot := hslope.div_const v
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ (slope f 0 t / v).re ∧ (slope f 0 t / v).im = 0 := by
    filter_upwards [hray, self_mem_nhdsWithin] with t ht htpos
    obtain ⟨ρ, hρ, hval⟩ := ht
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show t ≠ 0 from ne_of_gt htpos)
    have he : slope f 0 t / v = (((ρ / t : ℝ) : ℂ)) := by
      rw [slope_def_module, hf0, sub_zero, sub_zero, Complex.real_smul, hval]
      push_cast
      field_simp [hvne, htne]
    rw [he]
    exact ⟨by simpa using div_nonneg hρ (show 0 ≤ t from le_of_lt htpos), by simp⟩
  have hre : 0 ≤ (d / v).re := ge_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp hquot) (hev.mono fun _ h => h.1)
  have him : (d / v).im = 0 := by
    apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hquot)
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.2.symm)
  have hpos : 0 < (d / v).re := by
    apply lt_of_le_of_ne hre
    intro he
    apply div_ne_zero hd hvne
    exact Complex.ext he.symm him
  refine ⟨(d / v).re, hpos, ?_⟩
  apply (div_eq_iff hvne).mp
  exact Complex.ext rfl him

/-- Two disjoint embedded initial arcs with actual nonnegative unit-ray
germs have distinct directions. The overlap contradiction uses the same
positive radius in both original parameter intervals. -/
theorem initial_ray_directions_ne_of_disjoint
    {f g : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (Icc 0 δ)) (hg : ContinuousOn g (Icc 0 δ))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfi : InjOn f (Icc 0 δ)) (hgi : InjOn g (Icc 0 δ))
    {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hrf : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ f t = (ρ : ℂ) * v)
    (hrg : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ g t = (ρ : ℂ) * w)
    (hdis : Disjoint (f '' Ioc 0 δ) (g '' Ioc 0 δ)) : v ≠ w := by
  intro hvw
  subst w
  obtain ⟨r, hr, hrs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hrf.and hrg)
  change 0 < r at hr
  let a : ℝ := min δ r / 2
  have ha : 0 < a := half_pos (lt_min hδ hr)
  have haδ : a ≤ δ := (half_le_self (lt_min hδ hr).le).trans (min_le_left _ _)
  have har : a < r := (half_lt_self (lt_min hδ hr)).trans_le (min_le_right _ _)
  have hfa : f a ≠ 0 := by
    intro he
    exact ha.ne' (hfi ⟨ha.le, haδ⟩ ⟨le_rfl, hδ.le⟩ (he.trans hf0.symm))
  have hga : g a ≠ 0 := by
    intro he
    exact ha.ne' (hgi ⟨ha.le, haδ⟩ ⟨le_rfl, hδ.le⟩ (he.trans hg0.symm))
  let R : ℝ := min ‖f a‖ ‖g a‖ / 2
  have hR : 0 < R := half_pos (lt_min (norm_pos_iff.mpr hfa) (norm_pos_iff.mpr hga))
  have hRf : R < ‖f a‖ :=
    (half_lt_self (lt_min (norm_pos_iff.mpr hfa) (norm_pos_iff.mpr hga))).trans_le (min_le_left _ _)
  have hRg : R < ‖g a‖ :=
    (half_lt_self (lt_min (norm_pos_iff.mpr hfa) (norm_pos_iff.mpr hga))).trans_le (min_le_right _ _)
  have hfR : R ∈ Icc ‖f 0‖ ‖f a‖ := by rw [hf0, norm_zero]; exact ⟨hR.le, hRf.le⟩
  have hgR : R ∈ Icc ‖g 0‖ ‖g a‖ := by rw [hg0, norm_zero]; exact ⟨hR.le, hRg.le⟩
  obtain ⟨s, hs, hsR⟩ := intermediate_value_Icc ha.le
    (hf.mono (Icc_subset_Icc le_rfl haδ)).norm hfR
  obtain ⟨t, ht, htR⟩ := intermediate_value_Icc ha.le
    (hg.mono (Icc_subset_Icc le_rfl haδ)).norm hgR
  change ‖f s‖ = R at hsR
  change ‖g t‖ = R at htR
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (by
    intro he
    have hh := hsR
    rw [← he, hf0, norm_zero] at hh
    exact hR.ne' hh.symm)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro he
    have hh := htR
    rw [← he, hg0, norm_zero] at hh
    exact hR.ne' hh.symm)
  obtain ⟨ρ, hρ, hfs⟩ := (hrs ⟨hs0, hs.2.trans_lt har⟩).1
  obtain ⟨σ, hσ, hgt⟩ := (hrs ⟨ht0, ht.2.trans_lt har⟩).2
  have hρR : ρ = R := by
    rw [hfs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ, hv, mul_one] at hsR
    exact hsR
  have hσR : σ = R := by
    rw [hgt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ, hv, mul_one] at htR
    exact htR
  have heq : f s = g t := by rw [hfs, hgt, hρR, hσR]
  exact disjoint_left.mp hdis ⟨s, ⟨hs0, hs.2.trans haδ⟩, rfl⟩
    ⟨t, ⟨ht0, ht.2.trans haδ⟩, heq.symm⟩

/-- Distinct actual outward rays with positive endpoint speeds give a
non-cuspidal incoming/outgoing tangent ratio. -/
theorem neg_div_mem_slitPlane_of_distinct_positive_rays
    {d e v w : ℂ} {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hne : v ≠ w)
    (hd : d = (k : ℂ) * v) (he : e = (l : ℂ) * w) :
    -e / d ∈ slitPlane := by
  have hvne : v ≠ 0 := by intro h; simp [h] at hv
  have hwne : w ≠ 0 := by intro h; simp [h] at hw
  have hdne : d ≠ 0 := by rw [hd]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne') hvne
  have hene : e ≠ 0 := by rw [he]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne') hwne
  by_contra hnot
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not, neg_div, Complex.neg_re,
    Complex.neg_im, neg_eq_zero] at hnot
  have hre : 0 ≤ (e / d).re := by linarith [hnot.1]
  have hreal : e / d = (((e / d).re : ℝ) : ℂ) := Complex.ext rfl hnot.2
  have hnorm : ‖e / d‖ = (e / d).re := by
    conv_lhs => rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]
  have hnorm' : ‖e / d‖ = l / k := by
    rw [norm_div, hd, he, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk, abs_of_pos hl, hv, hw, mul_one, mul_one]
  have hquot : e / d = (((l / k : ℝ) : ℂ)) := by rwa [← hnorm, hnorm'] at hreal
  have heq : (l : ℂ) * w = (l : ℂ) * v := by
    calc
      (l : ℂ) * w = e := he.symm
      _ = (((l / k : ℝ) : ℂ)) * d := (div_eq_iff hdne).mp hquot
      _ = (l : ℂ) * v := by
        rw [hd]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
  exact hne (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne') heq).symm

end LowDimensionalTopology.Geometry.Teichmuller
