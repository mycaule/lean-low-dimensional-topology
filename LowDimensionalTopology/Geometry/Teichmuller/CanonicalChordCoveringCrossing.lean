/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The covering-sheet argument is adapted from Li-Zhong-QC-formalization,
commit 1c0d5473c020b66ed5106331a38a61536760b9b2,
LiZhongQC/Lemmas/StdGenLift.lean, s83sg_lift_cross.
The actual native polygon chords and the radial-sector partition are used here.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHandleChordGerms
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalChordRadialSectors

/-!
# The actual covering-sheet crossing of prescribed handle chords

The local sheet of the given covering carries the four native chord germs to
two complementary connected open sets. The full-period source condition
controls every part of the first lifted chord inside this sheet.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation

/-- A sheet over the actual radial chart carries the two periodic curves to
opposite complementary pieces of the complete lifted first curve. -/
theorem covering_chord_crossing {X : Type*} [TopologicalSpace X]
    {p₀ : UpperHalfPlane → X} (hp : IsCoveringMap p₀)
    {α β : ℝ → X} {a b : ℝ → UpperHalfPlane}
    (ha : Continuous a) (hb : Continuous b)
    (haα : ∀ t, p₀ (a t) = α t) (hbβ : ∀ t, p₀ (b t) = β t)
    (hαper : Function.Periodic α 1) (h0 : a 0 = b 0)
    (e : OpenPartialHomeomorph X ℂ) (ε θ₀ θ₁ θ₂ θ₃ : ℝ)
    (hα0 : α 0 ∈ e.source) (he0 : e (α 0) = 0) (hε : 0 < ε)
    (h01 : θ₀ < θ₁) (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃)
    (h3 : θ₃ < θ₀ + 2 * Real.pi)
    (hαe : ∀ t : ℝ, α t ∈ e.source ↔ ∃ n : ℤ, |t - n| < ε)
    (hαp : ∀ t, 0 < t → t < ε → e (α t) =
      ((t / ε : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))
    (hαm : ∀ t, -ε < t → t < 0 → e (α t) =
      ((-t / ε : ℝ) : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))
    (hβp : ∀ t, 0 < t → t < ε → e (β t) =
      ((t / ε : ℝ) : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))
    (hβm : ∀ t, -ε < t → t < 0 → e (β t) =
      ((-t / ε : ℝ) : ℂ) * Complex.exp ((θ₃ : ℂ) * Complex.I)) :
    ∃ N Wp Wm : Set UpperHalfPlane, IsOpen N ∧ a 0 ∈ N ∧ IsOpen Wp ∧ IsOpen Wm ∧
      IsConnected Wp ∧ IsConnected Wm ∧ Disjoint Wp Wm ∧ N \ range a = Wp ∪ Wm ∧
      (∃ ε > 0, ∀ s, 0 < s → s < ε → b s ∈ Wp) ∧
      (∃ ε > 0, ∀ s, -ε < s → s < 0 → b s ∈ Wm) := by
  have hαz : ∀ (t : ℝ) (n : ℤ), α (t + n) = α t := by
    intro t n
    simpa using (hαper.int_mul n) t
  -- the chart `E = e ∘ p₀` near `a 0`
  obtain ⟨q, hxq, hpq⟩ := hp.isLocalHomeomorph (a 0)
  let E : OpenPartialHomeomorph UpperHalfPlane ℂ := q.trans e
  have hEx : ∀ x, E x = e (p₀ x) := fun x => by rw [hpq]; rfl
  have hEsrc : ∀ x, x ∈ E.source ↔ x ∈ q.source ∧ q x ∈ e.source := fun x => by
    show x ∈ (q.trans e).source ↔ _
    rw [OpenPartialHomeomorph.trans_source]
    rfl
  have hx0 : a 0 ∈ E.source := by
    rw [hEsrc]
    refine ⟨hxq, ?_⟩
    rw [← hpq]
    rw [haα]
    exact hα0
  have hE0 : E (a 0) = 0 := by rw [hEx, haα, he0]
  have hEsrc_e : ∀ x ∈ E.source, p₀ x ∈ e.source := by
    intro x hx
    have := ((hEsrc x).1 hx).2
    rwa [← hpq] at this
  have hEt : E (a 0) ∈ E.target := E.map_source hx0
  obtain ⟨ρ0, hρ0, hρ0t⟩ : ∃ ρ0 > 0, Metric.ball (0 : ℂ) ρ0 ⊆ E.target := by
    have : E.target ∈ 𝓝 (0 : ℂ) := E.open_target.mem_nhds (by rwa [hE0] at hEt)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨r, hr, hsub⟩
  have hb0 : b 0 ∈ E.source := h0 ▸ hx0
  obtain ⟨ε1, hε1, hε1a, hε1b⟩ : ∃ ε1 > 0, (∀ t : ℝ, |t| < ε1 → a t ∈ E.source) ∧
      (∀ t : ℝ, |t| < ε1 → b t ∈ E.source) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), a t ∈ E.source :=
      ha.continuousAt.preimage_mem_nhds (E.open_source.mem_nhds hx0)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), b t ∈ E.source :=
      hb.continuousAt.preimage_mem_nhds (E.open_source.mem_nhds hb0)
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    refine ⟨r, hr, fun t ht => (h (by simpa [Real.dist_eq] using ht)).1,
      fun t ht => (h (by simpa [Real.dist_eq] using ht)).2⟩
  obtain ⟨ρ, hρ, hρρ0, hρ1, hρε⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ0 ∧ ρ ≤ 1 ∧ ε * ρ ≤ ε1 := by
    refine ⟨min ρ0 (min 1 (ε1 / ε)), lt_min hρ0 (lt_min one_pos (div_pos hε1 hε)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have : min ρ0 (min 1 (ε1 / ε)) ≤ ε1 / ε := (min_le_right _ _).trans (min_le_right _ _)
    calc ε * min ρ0 (min 1 (ε1 / ε)) ≤ ε * (ε1 / ε) := mul_le_mul_of_nonneg_left this hε.le
      _ = ε1 := by field_simp
  have hball_t : Metric.ball (0 : ℂ) ρ ⊆ E.target := fun z hz =>
    hρ0t (Metric.ball_subset_ball hρρ0 hz)
  have hEsymm : ∀ z ∈ E.target, E (E.symm z) = z := fun z hz => E.right_inv hz
  have hsymm_src : ∀ z ∈ E.target, E.symm z ∈ E.source := fun z hz => E.map_target hz
  have hasymm0 : E.symm 0 = a 0 := by
    have := E.left_inv hx0
    rwa [hE0] at this
  -- the rays lie on the line `a`
  have hray_a : ∀ z : ℂ,
      ((∃ s : ℝ, 0 ≤ s ∧ s < ρ ∧ z = (s : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) ∨
        (∃ s : ℝ, 0 ≤ s ∧ s < ρ ∧ z = (s : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) →
      E.symm z ∈ range a := by
    rintro z (⟨s, hs0, hsρ, rfl⟩ | ⟨s, hs0, hsρ, rfl⟩)
    · rcases hs0.lt_or_eq with hs | hs
      · have ht : |ε * s| < ε1 := by
          rw [abs_of_pos (mul_pos hε hs)]
          calc ε * s < ε * ρ := mul_lt_mul_of_pos_left hsρ hε
            _ ≤ ε1 := hρε
        have htε : ε * s < ε := by nlinarith [hρ1, hsρ, hε]
        have hax := hε1a _ ht
        have hE : E (a (ε * s)) = (s : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
          rw [hEx, haα, hαp _ (mul_pos hε hs) htε]
          congr 2
          field_simp
        refine ⟨ε * s, ?_⟩
        rw [← E.left_inv hax, hE]
      · refine ⟨0, ?_⟩
        rw [← hasymm0, ← hs]
        simp
    · rcases hs0.lt_or_eq with hs | hs
      · have ht : |-(ε * s)| < ε1 := by
          rw [abs_neg, abs_of_pos (mul_pos hε hs)]
          calc ε * s < ε * ρ := mul_lt_mul_of_pos_left hsρ hε
            _ ≤ ε1 := hρε
        have htε : ε * s < ε := by nlinarith [hρ1, hsρ, hε]
        have hax := hε1a _ ht
        have hE : E (a (-(ε * s))) = (s : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
          rw [hEx, haα, hαm _ (by linarith) (by linarith [mul_pos hε hs])]
          congr 2
          field_simp
        refine ⟨-(ε * s), ?_⟩
        rw [← E.left_inv hax, hE]
      · refine ⟨0, ?_⟩
        rw [← hasymm0, ← hs]
        simp
  obtain ⟨Sp, Sm, hSpo, hSmo, hSpc, hSmc, hSdisj, hSeq, hgermp, hgermm⟩ :=
    radial_sectors_split θ₀ θ₁ θ₂ θ₃ ρ h01 h12 h23 h3 hρ
  have hSp_sub : Sp ⊆ E.target := by
    intro z hz
    have h : z ∈ Sp ∪ Sm := Or.inl hz
    rw [← hSeq] at h
    exact hball_t h.1
  have hSm_sub : Sm ⊆ E.target := by
    intro z hz
    have h : z ∈ Sp ∪ Sm := Or.inr hz
    rw [← hSeq] at h
    exact hball_t h.1
  have hNeq : E.symm '' Metric.ball (0 : ℂ) ρ \ range a = E.symm '' (Sp ∪ Sm) := by
    rw [← hSeq]
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hxa⟩
      refine ⟨z, ⟨hz, fun hR => hxa (hray_a z hR)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzR⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      rintro ⟨t, ht⟩
      have hzt : z ∈ E.target := hball_t hz
      have hxs : a t ∈ E.source := ht ▸ hsymm_src z hzt
      have hEz : E (a t) = z := by rw [ht]; exact hEsymm z hzt
      rw [hEx, haα] at hEz
      have hαt : α t ∈ e.source := haα t ▸ hEsrc_e _ hxs
      obtain ⟨n, hn⟩ := (hαe t).1 hαt
      have hαu : α (t - n) = α t := by
        have := hαz (t - n) n
        rw [sub_add_cancel] at this
        exact this.symm
      rw [← hαu] at hEz
      have hzn : ‖z‖ < ρ := by simpa using hz
      rcases lt_trichotomy (t - n) 0 with hu | hu | hu
      · have hz2 := hαm (t - n) (by rw [abs_lt] at hn; linarith [hn.1]) hu
        rw [hz2] at hEz
        have hpos : 0 < -(t - n) / ε := div_pos (by linarith) hε
        apply hzR
        refine Or.inr ⟨-(t - n) / ε, hpos.le, ?_, hEz.symm⟩
        rw [← hEz, radial_norm _ _ hpos.le] at hzn
        exact hzn
      · rw [hu] at hEz
        rw [he0] at hEz
        apply hzR
        refine Or.inl ⟨0, le_rfl, hρ, ?_⟩
        rw [← hEz]
        simp
      · have hz2 := hαp (t - n) hu (by rw [abs_lt] at hn; linarith [hn.2])
        rw [hz2] at hEz
        have hpos : 0 < (t - n) / ε := div_pos hu hε
        apply hzR
        refine Or.inl ⟨(t - n) / ε, hpos.le, ?_, hEz.symm⟩
        rw [← hEz, radial_norm _ _ hpos.le] at hzn
        exact hzn
  have hsrc_symm : E.symm.source = E.target := rfl
  refine ⟨E.symm '' Metric.ball 0 ρ, E.symm '' Sp, E.symm '' Sm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact E.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball_t
  · exact ⟨0, Metric.mem_ball_self hρ, hasymm0⟩
  · exact E.symm.isOpen_image_of_subset_source hSpo hSp_sub
  · exact E.symm.isOpen_image_of_subset_source hSmo hSm_sub
  · exact hSpc.image _ (E.continuousOn_symm.mono hSp_sub)
  · exact hSmc.image _ (E.continuousOn_symm.mono hSm_sub)
  · rw [Set.disjoint_left]
    rintro x ⟨z1, hz1, rfl⟩ ⟨z2, hz2, h12'⟩
    have := congrArg E h12'
    rw [hEsymm z1 (hSp_sub hz1), hEsymm z2 (hSm_sub hz2)] at this
    exact Set.disjoint_left.1 hSdisj hz1 (this ▸ hz2)
  · rw [hNeq, Set.image_union]
  · refine ⟨ε * ρ, mul_pos hε hρ, fun s hs hsδ => ?_⟩
    have hsε : s < ε := lt_of_lt_of_le hsδ (by nlinarith)
    have hs1 : |s| < ε1 := by
      rw [abs_of_pos hs]; exact lt_of_lt_of_le hsδ hρε
    have hbx := hε1b s hs1
    have hE : E (b s) = ((s / ε : ℝ) : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) := by
      rw [hEx, hbβ, hβp s hs hsε]
    have hpos : 0 < s / ε := div_pos hs hε
    have hlt : s / ε < ρ := by rw [div_lt_iff₀ hε]; linarith
    refine ⟨_, hgermp _ hpos hlt, ?_⟩
    rw [← hE, E.left_inv hbx]
  · refine ⟨ε * ρ, mul_pos hε hρ, fun s hs hsδ => ?_⟩
    have hsε : -ε < s := by nlinarith
    have hs1 : |s| < ε1 := by
      rw [abs_of_neg hsδ]; linarith
    have hbx := hε1b s hs1
    have hE : E (b s) = ((-s / ε : ℝ) : ℂ) * Complex.exp ((θ₃ : ℂ) * Complex.I) := by
      rw [hEx, hbβ, hβm s hsε hsδ]
    have hpos : 0 < -s / ε := div_pos (by linarith) hε
    have hlt : -s / ε < ρ := by rw [div_lt_iff₀ hε]; linarith
    refine ⟨_, hgermm _ hpos hlt, ?_⟩
    rw [← hE, E.left_inv hbx]

end LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation Surfaces.HandleChord CanonicalAxisSeparation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

/-- The lifts of the prescribed last-handle chords cross in a sheet of the
actual given half-plane covering. -/
theorem last_chord_lifts_cross (P : NormalizedCanonicalFuchsianModel hg e m)
    (a b : C(ℝ, ℍ)) (h0 : a 0 = b 0)
    (hpa : ∀ t, P.model.halfPlaneCover (a t) =
      (m.marking.toHomeomorph.symm.trans e).symm
        (periodicLoop (aChord (finalHandle hg)) t))
    (hpb : ∀ t, P.model.halfPlaneCover (b t) =
      (m.marking.toHomeomorph.symm.trans e).symm
        (periodicLoop (bChord (finalHandle hg)) t)) :
    ∃ N Wp Wm : Set ℍ, IsOpen N ∧ a 0 ∈ N ∧ IsOpen Wp ∧ IsOpen Wm ∧
      IsConnected Wp ∧ IsConnected Wm ∧ Disjoint Wp Wm ∧ N \ range a = Wp ∪ Wm ∧
      (∃ ε > 0, ∀ s, 0 < s → s < ε → b s ∈ Wp) ∧
      (∃ ε > 0, ∀ s, -ε < s → s < 0 → b s ∈ Wm) := by
  let eP := m.marking.toHomeomorph.symm.trans e
  let i := finalHandle hg
  obtain ⟨E, _hEt, ha0, hE0, hae, hap, ham, hbp, hbm⟩ := exists_chord_chart_germs i
  obtain ⟨h01, h12, h23, h3⟩ := chord_angles_ordered i
  have hpa' : ∀ t, (eP ∘ P.model.halfPlaneCover) (a t) = periodicLoop (aChord i) t := by
    intro t
    change eP (P.model.halfPlaneCover (a t)) = _
    rw [hpa]
    exact eP.apply_symm_apply _
  have hpb' : ∀ t, (eP ∘ P.model.halfPlaneCover) (b t) = periodicLoop (bChord i) t := by
    intro t
    change eP (P.model.halfPlaneCover (b t)) = _
    rw [hpb]
    exact eP.apply_symm_apply _
  exact covering_chord_crossing
    (P.model.halfPlaneCover_covering.homeomorph_comp eP) a.continuous b.continuous
    hpa' hpb' (periodicLoop_periodic (aChord i)) h0 E (1 / 2) _ _ _ _
    ha0 hE0 (by norm_num) h01 h12 h23 h3 hae hap ham hbp hbm

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
