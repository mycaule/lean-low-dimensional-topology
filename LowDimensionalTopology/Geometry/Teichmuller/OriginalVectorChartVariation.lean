module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorChartExtension
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Topology.Homotopy.Basic

/-!
# Smooth local variations supported in an original chart

The compact plane perturbation extends through the same original chart.
Its joint smoothness persists across the support boundary. Scaling its
time parameter gives an actual homotopy to the identity on the original
surface, so the family lies in the existing homotopy-identity subgroup.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorVariation

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Compact chart extension retains joint smoothness in time and position. -/
theorem extendInChart_joint_contMDiffOn (R : RiemannSurface X)
    (e : OriginalComplexChart R) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ e.val.target) (F : ℝ → (ℂ ≃ₘ[ℝ] ℂ))
    (hfix : ∀ t z, z ∉ K → F t z = z) (ε : ℝ)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2)
      (Ioo (-ε) ε ×ˢ univ)) :
    let := R.toRiemannAtlas.toChartedSpace
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × X => extendInChart e.val (F p.1) p.2)
      (Ioo (-ε) ε ×ˢ univ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let := R.t2Space
  dsimp only
  have he : e.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.subset_maximalAtlas e.property
  have hC : IsCompact (e.val.symm '' K) :=
    hK.image_of_continuousOn (e.val.continuousOn_symm.mono hKt)
  intro p hp
  by_cases hx : p.2 ∈ e.val.source
  · have ht := plane_mapsTo_of_fixed_compl (F p.1) hKt (hfix p.1)
      (e.val.map_source hx)
    have hpair : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun q : ℝ × X => (q.1, e.val q.2)) p :=
      contMDiffAt_fst.prodMk_space
        ((contMDiffAt_of_mem_maximalAtlas he hx).comp p contMDiffAt_snd)
    have hJ : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × ℂ => F q.1 q.2) (p.1, e.val p.2) :=
      (hF.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨hp.1, mem_univ _⟩)).contMDiffAt
    have hs := (contMDiffAt_symm_of_mem_maximalAtlas he ht).comp p (hJ.comp p hpair)
    apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have hnear : ∀ᶠ q : ℝ × X in 𝓝 p, q.2 ∈ e.val.source :=
      continuous_snd.continuousAt.eventually (e.val.open_source.mem_nhds hx)
    filter_upwards [hnear] with q hq
    exact extendInChart_eq e.val (F q.1) hq
  · have hxC : p.2 ∉ e.val.symm '' K := by
      rintro ⟨z, hz, heq⟩
      exact hx (heq ▸ e.val.map_target (hKt hz))
    apply (contMDiffAt_snd.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have hnear : ∀ᶠ q : ℝ × X in 𝓝 p, q.2 ∉ e.val.symm '' K :=
      continuous_snd.continuousAt.eventually (hC.isClosed.isOpen_compl.mem_nhds hxC)
    filter_upwards [hnear] with q hq
    exact extendInChart_eq_self e.val (F q.1) (hfix q.1) hq

/-- A compact smooth plane field inside an original chart gives an actual
local family in the original homotopy-identity group. Its velocity in that
chart is the same prescribed plane field. -/
theorem exists_original_chart_variation (R : ClosedRiemannSurface X)
    (e : OriginalComplexChart R.toRiemannSurface) {W : ℂ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hcompact : HasCompactSupport W)
    (hWt : tsupport W ⊆ e.val.target) :
    let := R.toRiemannAtlas.toChartedSpace
    ∃ ε : ℝ, 0 < ε ∧
      ∃ Phi : ℝ → ↥(OrientedSurfaceAut.homotopyIdentitySubgroup R),
        (∀ t, |t| < ε → ∀ x,
          (Phi t).val.smooth.toHomeomorph x =
            extendInChart e.val (planePerturbation W t) x) ∧
        (∀ x, (Phi 0).val.smooth.toHomeomorph x = x) ∧
        ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun p : ℝ × X => (Phi p.1).val.smooth.toHomeomorph p.2)
          (Ioo (-ε) ε ×ˢ univ) ∧
        (∀ x, x ∈ e.val.source →
          HasDerivAt (fun t : ℝ => e.val ((Phi t).val.smooth.toHomeomorph x))
            (W (e.val x)) 0) ∧
        (∀ t x, x ∉ e.val.symm '' tsupport W →
          (Phi t).val.smooth.toHomeomorph x = x) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  obtain ⟨ε, hε, F, hformula, hpos, hfix⟩ := exists_compact_plane_variation hW hcompact
  have hzero : ∀ z, F 0 z = z := by
    intro z
    rw [hformula 0 (by simpa using hε), planePerturbation_zero]
  have hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2)
      (Ioo (-ε) ε ×ˢ univ) := by
    apply (planePerturbation_contDiff hW).contDiffOn.congr
    intro p hp
    exact congrFun (hformula p.1 (abs_lt.mpr hp.1)) p.2
  have hJ := extendInChart_joint_contMDiffOn R.toRiemannSurface e
    hcompact hWt F hfix ε hF
  let A (t : ℝ) : OrientedSurfaceAut R :=
    chartExtensionAut R e hcompact hWt (F t) (hfix t) (hpos t)
  have hzeroX (x : X) : (A 0).smooth.toHomeomorph x = x := by
    change extendInChart e.val (F 0) x = x
    by_cases hx : x ∈ e.val.source
    · rw [extendInChart_eq e.val (F 0) hx, hzero, e.val.left_inv hx]
    · simp only [extendInChart, ite_eq_right hx]
  have hhom (t : ℝ) (ht : |t| < ε) :
      ContinuousMap.Homotopic (A t).continuousMap (ContinuousMap.id X) := by
    refine ⟨{
      toFun := fun p : unitInterval × X =>
        extendInChart e.val (F ((1 - (p.1 : ℝ)) * t)) p.2
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · apply hJ.continuousOn.comp_continuous
        (show Continuous (fun p : unitInterval × X => ((1 - (p.1 : ℝ)) * t, p.2)) by
          fun_prop)
      intro p
      have hs : |(1 - (p.1 : ℝ)) * t| ≤ |t| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
        nlinarith [p.1.property.1, abs_nonneg t]
      exact ⟨abs_lt.mp (hs.trans_lt ht), mem_univ _⟩
    · intro x
      change extendInChart e.val (F ((1 - (0 : ℝ)) * t)) x =
        extendInChart e.val (F t) x
      rw [sub_zero, one_mul]
    · intro x
      change extendInChart e.val (F ((1 - (1 : ℝ)) * t)) x = x
      rw [sub_self, zero_mul]
      exact hzeroX x
  let Phi (t : ℝ) : ↥(OrientedSurfaceAut.homotopyIdentitySubgroup R) :=
    if ht : |t| < ε then ⟨A t, hhom t ht⟩ else 1
  have hPhi (t : ℝ) (ht : |t| < ε) (x : X) :
      (Phi t).val.smooth.toHomeomorph x = extendInChart e.val (F t) x := by
    simp only [Phi, dite_eq_left ht]
    rfl
  refine ⟨ε, hε, Phi, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    rw [hPhi t ht x, hformula t ht]
  · intro x
    rw [hPhi 0 (by simpa using hε) x]
    exact hzeroX x
  · apply hJ.congr
    intro p hp
    exact hPhi p.1 (abs_lt.mpr hp.1) p.2
  · intro x hx
    have heq : (fun t : ℝ => e.val ((Phi t).val.smooth.toHomeomorph x)) =ᶠ[𝓝 0]
        (fun t : ℝ => planePerturbation W t (e.val x)) := by
      have hmem : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) :=
        isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩
      filter_upwards [hmem] with t ht
      rw [hPhi t (abs_lt.mpr ht) x, extendInChart_eq e.val (F t) hx,
        e.val.right_inv (plane_mapsTo_of_fixed_compl (F t) hWt (hfix t)
          (e.val.map_source hx)), hformula t (abs_lt.mpr ht)]
    exact (planePerturbation_hasDerivAt W (e.val x)).congr_of_eventuallyEq heq
  · intro t x hx
    by_cases ht : |t| < ε
    · rw [hPhi t ht x]
      exact extendInChart_eq_self e.val (F t) (hfix t) hx
    · simp only [Phi, dite_eq_right ht]
      rfl

end LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorVariation
