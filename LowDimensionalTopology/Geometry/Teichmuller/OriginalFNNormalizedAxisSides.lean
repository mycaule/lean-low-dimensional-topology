/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedUnitAxisAnchor
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedAxisOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNormalizedLiftOrientation
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.HalfPlaneAxisSideHomologyChart

/-! A genuine anchored normalized marked lift preserves both entire
physical sides. Its complete increasing axis clock is onto because a
homeomorphism sends the closed complete axis to a closed set; no
unstated converse axis-preservation premise is needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian Auxiliary.Topology

/-- The increasing complete-axis clock of a genuine half-plane
homeomorphism is onto, using the closedness of the complete axis. -/
theorem halfPlane_homeomorph_axis_clock_surjective
    (F : ℍ ≃ₜ ℍ) (κ : ℝ → ℝ) (hc : Continuous κ) (hm : StrictMono κ)
    (hκ : ∀ r, F (imaginaryAxisParam r) = imaginaryAxisParam (κ r)) : Function.Surjective κ := by
  have hclosed := F.isClosedMap _ imaginaryAxisParam_isometry.isClosedEmbedding.isClosed_range
  have hpre := hclosed.preimage imaginaryAxisParam_isometry.continuous
  have he : imaginaryAxisParam ⁻¹' (F '' range imaginaryAxisParam) = range κ := by
    ext r
    constructor
    · rintro ⟨z, ⟨a, rfl⟩, ha⟩
      exact ⟨a, imaginaryAxisParam_isometry.injective ((hκ a).symm.trans ha)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨imaginaryAxisParam a, mem_range_self a, hκ a⟩
  rw [he] at hpre
  have hne : (range κ).Nonempty := ⟨κ 0, mem_range_self 0⟩
  have hnoLow : ¬ BddBelow (range κ) := by
    intro hb
    obtain ⟨a, ha⟩ := hpre.csInf_mem hne hb
    have hmin := csInf_le hb (mem_range_self (a - 1))
    rw [← ha] at hmin
    exact (not_lt_of_ge hmin) (hm (by linarith : a - 1 < a))
  have hnoHigh : ¬ BddAbove (range κ) := by
    intro hb
    obtain ⟨a, ha⟩ := hpre.csSup_mem hne hb
    have hmax := le_csSup hb (mem_range_self (a + 1))
    rw [← ha] at hmax
    exact (not_lt_of_ge hmax) (hm (by linarith : a < a + 1))
  intro y
  obtain ⟨v, hv, hvy⟩ := not_bddBelow_iff.mp hnoLow y
  obtain ⟨w, hw, hyw⟩ := not_bddAbove_iff.mp hnoHigh y
  exact (isPreconnected_range hc).ordConnected.out hv hw ⟨hvy.le, hyw.le⟩

namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} {D₀ : OriginalFNRealization M inc}
    {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}

set_option maxHeartbeats 1000000 in
/-- The same actual normalized marked lift preserves both strict
half-planes once its positive full-period axes are truly anchored at `I`.
Orientation, complete axis direction and the converse axis condition are
all produced from the original records and the genuine covering square. -/
theorem normalizedLift_real_sides_of_unit_anchor
    (t : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3))
    {Γ₀ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp₀ : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ₀ M.halfPlaneCover)
    (hp : let := m.surface.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ N.halfPlaneCover)
    (A₀ Q₀ A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (s₀ s : ℝ) (hs₀ : 0 < s₀) (hs : 0 < s)
    (hA₀ : A₀ ∈ Γ₀) (hA : A ∈ Γ)
    (hcov₀ : LiZhongQC.Covers M.halfPlaneCover A₀ (D₀.cuff j).toLoop)
    (hcov : LiZhongQC.Covers N.halfPlaneCover A (D.cuff j).toLoop)
    (hQ₀ : realSLMobius (Q₀ * A₀ * Q₀⁻¹) = realSLMobius (hLogDilationSL s₀))
    (hQ : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, LiZhongQC.adjustProjection N.halfPlaneCover Q (F z) =
      t.map (LiZhongQC.adjustProjection M.halfPlaneCover Q₀ z))
    (hFi : F UpperHalfPlane.I = UpperHalfPlane.I) (z : ℍ) :
    ((F z).re < 0 ↔ z.re < 0) ∧ (0 < (F z).re ↔ 0 < z.re) := by
  have hi : imaginaryAxisParam 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext_re_im <;> simp [imaginaryAxisParam]
  have hanchor : (F (imaginaryAxisParam 0)).re = 0 := by rw [hi, hFi]; rfl
  obtain ⟨κ, hκc, hκm, hκ⟩ := t.anchored_normalized_axis_strictMono j hp₀ hp
    A₀ Q₀ A Q s₀ s hs₀ hs hA₀ hA hcov₀ hcov hQ₀ hQ F hF hanchor
  have hsurj := halfPlane_homeomorph_axis_clock_surjective F κ hκc hκm hκ
  have hparam (w : ℍ) (hw : w.re = 0) : imaginaryAxisParam (Real.log w.im) = w := by
    apply UpperHalfPlane.ext_re_im
    · simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re] using hw.symm
    · exact Real.exp_log w.im_pos
  have haxis (w : ℍ) : (F w).re = 0 ↔ w.re = 0 := by
    constructor
    · intro hw
      obtain ⟨r, hr⟩ := hsurj (Real.log (F w).im)
      have hh := hκ r
      rw [hr, hparam (F w) hw] at hh
      have he := congrArg UpperHalfPlane.re (F.injective hh)
      simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re] using he.symm
    · intro hw
      rw [← hparam w hw, hκ]
      rfl
  have hκ0 : κ 0 = 0 := by
    have hh := hκ 0
    rw [hi, hFi, ← hi] at hh
    exact (imaginaryAxisParam_isometry.injective hh).symm
  have hclock (w : ℍ) (hw : w.re = 0) (hwi : w ≠ UpperHalfPlane.I) :
      0 < Real.log (F w).im * Real.log w.im := by
    let r := Real.log w.im
    have hr : r ≠ 0 := by
      intro he
      apply hwi
      calc
        w = imaginaryAxisParam r := (hparam w hw).symm
        _ = UpperHalfPlane.I := by rw [he, hi]
    have hlog : Real.log (F w).im = κ r := by
      rw [← hparam w hw, hκ]
      simp only [imaginaryAxisParam, UpperHalfPlane.mk_im, Real.log_exp]
      rfl
    rw [hlog]
    change 0 < κ r * r
    rcases lt_or_gt_of_ne hr with hn | hp
    · exact mul_pos_of_neg_of_neg (by simpa only [hκ0] using hκm hn) hn
    · exact mul_pos (by simpa only [hκ0] using hκm hp) hp
  let H := RiemannSurface.ofManifold ℍ
  exact halfPlane_axis_sides_preserved_of_chart_homologicalOrientation
    H.toRiemannAtlas.toChartedSpace H.complexHomologicalOrientation F hFi
    (t.normalizedLift_comap_complexHomologicalOrientation Q₀ Q F hF) haxis hclock z

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
