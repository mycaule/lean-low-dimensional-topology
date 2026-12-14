module

public import LowDimensionalTopology.External.LiZhongQC.Ch07.S25_QuadraticDifferentials
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Nearby points at a small actual polygon corner

The actual one-sided derivatives in `PhiPolygon.angle_def` determine an
open sector condition on nearby side points. The condition is preserved by
a complex coordinate with nonzero derivative at the common vertex. This
uses only the supplied C1 sides; it imposes no speed condition on a path
whose trace follows those sides.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

/-- The actual interior angle gives a strict sector inequality for the two
outward endpoint directions when it is smaller than `θ ≤ π`. -/
theorem phiPolygon_corner_tangent_sector
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] (P : PhiPolygon φ n) (j : Fin n)
    {θ : ℝ} (hθ : θ ≤ Real.pi) (hangle : P.angle j < θ) :
    Real.cos θ *
        ‖-derivWithin (P.side (j - 1)) (Icc 0 1) 1 /
          derivWithin (P.side j) (Icc 0 1) 0‖ <
      (-derivWithin (P.side (j - 1)) (Icc 0 1) 1 /
        derivWithin (P.side j) (Icc 0 1) 0).re := by
  obtain ⟨hu, hv⟩ := b2_p4_uv_ne_zero P j
  have hw : -derivWithin (P.side (j - 1)) (Icc 0 1) 1 /
      derivWithin (P.side j) (Icc 0 1) 0 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hv) hu
  obtain ⟨k, hk⟩ := P.angle_def j
  have hcos : Real.cos (P.angle j) =
      Real.cos (Complex.arg (-derivWithin (P.side (j - 1)) (Icc 0 1) 1 /
        derivWithin (P.side j) (Icc 0 1) 0)) := by
    rw [hk]
    rw [show 2 * (k : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi _ k
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (P.angle_mem j).1.le hθ hangle
  rw [hcos, Complex.cos_arg hw] at hlt
  exact (lt_div_iff₀ (norm_pos_iff.mpr hw)).mp hlt

/-- Nonzero one-sided derivatives at a shared zero control the sector of
two independently chosen nearby endpoint values. -/
theorem complex_corner_values_in_sector
    {f g : ℝ → ℂ} {u v : ℂ} {θ : ℝ}
    (hf : HasDerivWithinAt f u (Icc (0 : ℝ) 1) 0)
    (hg : HasDerivWithinAt g v (Icc (0 : ℝ) 1) 1)
    (hf0 : f 0 = 0) (hg1 : g 1 = 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hsector : Real.cos θ * ‖-v / u‖ < (-v / u).re) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ s ∈ Ioo (1 - ε) 1, ∀ t ∈ Ioo (0 : ℝ) ε,
        f t ≠ 0 ∧ g s ≠ 0 ∧
          Real.cos θ * ‖g s / f t‖ < (g s / f t).re := by
  have hflim : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioc 0 1)).mp
      (hf.mono Ioc_subset_Icc_self)
    simpa only [nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] using h
  have hglim : Tendsto (slope g 1) (𝓝[<] (1 : ℝ)) (𝓝 v) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (1 : ℝ) ∉ Ico 0 1)).mp
      (hg.mono Ico_subset_Icc_self)
    simpa only [nhdsWithin_Ico_eq_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] using h
  let A : ℝ → ℂ := fun s => -slope g 1 s
  let B : ℝ → ℂ := slope f 0
  let L : Filter (ℝ × ℝ) := (𝓝[<] (1 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))
  have hA : Tendsto (fun st : ℝ × ℝ => A st.1) L (𝓝 (-v)) :=
    hglim.neg.comp tendsto_fst
  have hB : Tendsto (fun st : ℝ × ℝ => B st.2) L (𝓝 u) :=
    hflim.comp tendsto_snd
  have hquot := hA.div hB hu
  have he : ∀ᶠ st : ℝ × ℝ in L,
      A st.1 ≠ 0 ∧ B st.2 ≠ 0 ∧
        Real.cos θ * ‖A st.1 / B st.2‖ < (A st.1 / B st.2).re := by
    filter_upwards [hA.eventually (eventually_ne_nhds (neg_ne_zero.mpr hv)),
      hB.eventually (eventually_ne_nhds hu),
      (hquot.norm.const_mul (Real.cos θ)).eventually_lt
        (Complex.continuous_re.continuousAt.tendsto.comp hquot) hsector]
      with st hAn hBn hlt using ⟨hAn, hBn, hlt⟩
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.mp he
  obtain ⟨a, ha, haps⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hpa
  obtain ⟨b, hb, hbps⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpb
  let ε : ℝ := min (1 - a) (min b 1)
  have hε : 0 < ε := lt_min (sub_pos.mpr ha) (lt_min hb zero_lt_one)
  have hεa : ε ≤ 1 - a := min_le_left _ _
  have hεb : ε ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, hε1, ?_⟩
  intro s hs t ht
  obtain ⟨hAn, hBn, hlt⟩ := hab (haps ⟨by linarith [hs.1], hs.2⟩)
    (hbps ⟨ht.1, ht.2.trans_le hεb⟩)
  have hts : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hss : 1 - (s : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hs.2).ne'
  have hAs : A s = g s / ((1 - s : ℝ) : ℂ) := by
    dsimp only [A]
    rw [slope_def_module, hg1, sub_zero, Complex.real_smul]
    push_cast
    rw [show (s : ℂ) - 1 = -(1 - s) by ring, inv_neg]
    ring
  have hBt : B t = f t / (t : ℂ) := by
    dsimp only [B]
    rw [slope_def_module, hf0, sub_zero, sub_zero, Complex.real_smul]
    push_cast
    ring
  have hfne : f t ≠ 0 := by
    intro h
    apply hBn
    rw [hBt, h, zero_div]
  have hgne : g s ≠ 0 := by
    intro h
    apply hAn
    rw [hAs, h, zero_div]
  refine ⟨hfne, hgne, ?_⟩
  have hratio : g s / f t = (((1 - s) / t : ℝ) : ℂ) * (A s / B t) := by
    rw [hAs, hBt]
    push_cast
    field_simp [hts, hss, hfne]
  have hpos : 0 < (1 - s) / t := div_pos (sub_pos.mpr hs.2) ht.1
  rw [hratio, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith [mul_lt_mul_of_pos_left hlt hpos]

/-- A small actual polygon angle remains a strict sector after applying
the supplied complex coordinate at its vertex. -/
theorem phiPolygon_corner_values_in_sector
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] (P : PhiPolygon φ n) (j : Fin n)
    {H : ℂ → ℂ} {d : ℂ} (hH : HasDerivAt H d (P.vert j))
    (hH0 : H (P.vert j) = 0) (hd : d ≠ 0)
    {θ : ℝ} (hθ : θ ≤ Real.pi) (hangle : P.angle j < θ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ s ∈ Ioo (1 - ε) 1, ∀ t ∈ Ioo (0 : ℝ) ε,
        H (P.side j t) ≠ 0 ∧ H (P.side (j - 1) s) ≠ 0 ∧
          Real.cos θ * ‖H (P.side (j - 1) s) / H (P.side j t)‖ <
            (H (P.side (j - 1) s) / H (P.side j t)).re := by
  let u := derivWithin (P.side j) (Icc (0 : ℝ) 1) 0
  let v := derivWithin (P.side (j - 1)) (Icc (0 : ℝ) 1) 1
  obtain ⟨hu, hv⟩ := b2_p4_uv_ne_zero P j
  have hside0 : HasDerivWithinAt (P.side j) u (Icc (0 : ℝ) 1) 0 :=
    ((P.side_straight j).2.differentiableOn one_ne_zero 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
  have hside1 : HasDerivWithinAt (P.side (j - 1)) v (Icc (0 : ℝ) 1) 1 :=
    ((P.side_straight (j - 1)).2.differentiableOn one_ne_zero 1
      ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
  have hstart : P.vert j = P.side j 0 := (P.side_start j).symm
  have hend : P.vert j = P.side (j - 1) 1 := by
    simpa only [sub_add_cancel] using (P.side_end (j - 1)).symm
  have hF : HasDerivWithinAt (fun t => H (P.side j t)) (u * d) (Icc (0 : ℝ) 1) 0 := by
    simpa only [Function.comp_def, smul_eq_mul] using
      hH.scomp_hasDerivWithinAt_of_eq 0 hside0 hstart
  have hG : HasDerivWithinAt (fun s => H (P.side (j - 1) s)) (v * d)
      (Icc (0 : ℝ) 1) 1 := by
    simpa only [Function.comp_def, smul_eq_mul] using
      hH.scomp_hasDerivWithinAt_of_eq 1 hside1 hend
  apply complex_corner_values_in_sector hF hG
    (by rw [← hstart, hH0]) (by rw [← hend, hH0]) (mul_ne_zero hu hd) (mul_ne_zero hv hd)
  have hratio : -(v * d) / (u * d) = -v / u := by
    rw [← neg_mul, mul_div_mul_right _ _ hd]
  rw [hratio]
  exact phiPolygon_corner_tangent_sector P j hθ hangle

end LowDimensionalTopology.Geometry.Teichmuller
