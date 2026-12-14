module

public import LowDimensionalTopology.Statements.Teichmuller.QuadraticHorizontalCycleCarrier
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHorizontalSideSegment
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Proper zero-free subpaths of the actual horizontal leaf circle

The original leaf input supplies local natural coordinates with constant
imaginary coordinate. Its half-open embedding makes every proper closed
subpath injective. The intermediate value theorem identifies each local
coordinate image with the entire segment between its endpoints, retaining
the original continuous clock. No shortest-path property is assumed.

This gives a geometric segment, not the differentiable horizontal parameter
required by the full finite cycle carrier.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

private theorem leaf_image_eq_segment_of_im_const
    {f : unitInterval → ℂ} {a b : unitInterval} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (him : ∀ u ∈ Icc a b, (f u).im = (f a).im) :
    f '' Icc a b = segment ℝ (f a) (f b) := by
  have hRc : ContinuousOn (fun u => (f u).re) (Icc a b) :=
    Complex.continuous_re.comp_continuousOn hc
  have hRi : InjOn (fun u => (f u).re) (Icc a b) := by
    intro u hu v hv heq
    exact hi hu hv (Complex.ext heq ((him u hu).trans (him v hv).symm))
  have hRimage : (fun u => (f u).re) '' Icc a b = segment ℝ (f a).re (f b).re := by
    rcases hRc.strictMonoOn_of_injOn_Icc' hab hRi with hm | ha
    · have hend : (f a).re ≤ (f b).re :=
        hm.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
      exact (hRc.image_Icc_of_monotoneOn hab hm.monotoneOn).trans (segment_eq_Icc hend).symm
    · have hend : (f b).re ≤ (f a).re :=
        ha.antitoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
      calc
        _ = Icc (f b).re (f a).re :=
          ContinuousOn.image_Icc_of_antitoneOn
            (f := fun u : unitInterval => (f u).re) hab hRc ha.antitoneOn
        _ = segment ℝ (f b).re (f a).re := (segment_eq_Icc hend).symm
        _ = segment ℝ (f a).re (f b).re := by rw [segment_symm]
  let B : ℝ →ᵃ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap.toAffineMap +
    AffineMap.const ℝ ℝ (((f a).im : ℂ) * Complex.I)
  have hB (v : ℝ) : B v = (v : ℂ) + ((f a).im : ℂ) * Complex.I := rfl
  have hBf (u : unitInterval) (hu : u ∈ Icc a b) : B (f u).re = f u := by
    rw [hB]
    apply Complex.ext
    · simp
    · simpa using (him u hu).symm
  calc
    f '' Icc a b = B '' ((fun u => (f u).re) '' Icc a b) := by
      rw [image_image]
      apply Set.image_congr
      intro u hu
      exact (hBf u hu).symm
    _ = B '' segment ℝ (f a).re (f b).re := congrArg (Set.image B) hRimage
    _ = segment ℝ (B (f a).re) (B (f b).re) := image_segment ℝ B _ _
    _ = segment ℝ (f a) (f b) := by
      rw [hBf a (left_mem_Icc.mpr hab), hBf b (right_mem_Icc.mpr hab)]

theorem leaf_loop_injOn_proper_interval
    {a : UpperHalfPlane} (C : Path a a)
    (hi : InjOn C (Ico (0 : unitInterval) 1))
    {s t : unitInterval} (hproper : 0 < s ∨ t < 1) : InjOn C (Icc s t) := by
  rcases hproper with hs0 | ht1
  · intro u hu v hv he
    by_cases hu1 : u = 1
    · subst u
      by_cases hv1 : v = 1
      · exact hv1.symm
      have hzv : (0 : unitInterval) = v :=
        hi ⟨bot_le, zero_lt_one⟩ ⟨bot_le, lt_of_le_of_ne le_top hv1⟩
          (C.source.trans (C.target.symm.trans he))
      exact False.elim ((not_le_of_gt hs0) (hv.1.trans_eq hzv.symm))
    · by_cases hv1 : v = 1
      · subst v
        have huz : u = (0 : unitInterval) :=
          hi ⟨bot_le, lt_of_le_of_ne le_top hu1⟩ ⟨bot_le, zero_lt_one⟩
            (he.trans (C.target.trans C.source.symm))
        exact False.elim ((not_le_of_gt hs0) (hu.1.trans_eq huz))
      · exact hi ⟨bot_le, lt_of_le_of_ne le_top hu1⟩
          ⟨bot_le, lt_of_le_of_ne le_top hv1⟩ he
  · apply hi.mono
    intro u hu
    exact ⟨bot_le, hu.2.trans_lt ht1⟩

/-- A proper original subpath of the embedded horizontal leaf circle is a
quadratic segment whenever its open interior avoids the actual lifted zeros.
The original subpath parameter is retained and need not be differentiable. -/
theorem native_horizontal_leaf_subpath_isQuadraticSegment
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (_hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a : UpperHalfPlane} (C : Path a a), IsActualHorizontalLeafLoop ψ C →
        ∀ s t : unitInterval, s < t → (0 < s ∨ t < 1) →
          (∀ u ∈ Ioo s t, ψ (C u : ℂ) ≠ 0) →
          IsQuadraticSegment upperHalfNativeSurface qH (C.subpath s t).toContinuousMap := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a C hC s t hst hproper hregular
  let L := C.subpath s t
  have hi : InjOn C (Icc s t) := leaf_loop_injOn_proper_interval C hC.1 hproper
  have hLi : Function.Injective L := by
    intro u v he
    change C (Icc.convexComb s t u) = C (Icc.convexComb s t v) at he
    have htime := hi ⟨Icc.le_convexComb hst.le u, Icc.convexComb_le hst.le u⟩
      ⟨Icc.le_convexComb hst.le v, Icc.convexComb_le hst.le v⟩ he
    have hreal := congrArg (fun z : unitInterval => (z : ℝ)) htime
    rw [Icc.coe_convexComb, Icc.coe_convexComb] at hreal
    apply Subtype.ext
    have hpos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
    have hmul : ((t : ℝ) - (s : ℝ)) * (u : ℝ) =
        ((t : ℝ) - (s : ℝ)) * (v : ℝ) := by nlinarith only [hreal]
    exact mul_left_cancel₀ hpos.ne' hmul
  have hchart (z : UpperHalfPlane) : chartAt ℂ z = UpperHalfPlane.ofComplex.symm := by
    have hz := chart_mem_atlas ℂ z
    change chartAt ℂ z ∈ ({UpperHalfPlane.ofComplex.symm} :
      Set (OpenPartialHomeomorph UpperHalfPlane ℂ)) at hz
    exact Set.mem_singleton_iff.mp hz
  refine ⟨hLi, ?_⟩
  intro u₀ hu₀0 hu₀1
  let v := Icc.convexComb s t u₀
  have hv : v ∈ Ioo s t := by
    constructor
    · change (s : ℝ) < (v : ℝ)
      dsimp only [v]
      rw [Icc.coe_convexComb]
      have hpos := mul_pos hu₀0 (sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst))
      nlinarith only [hpos]
    · change (v : ℝ) < (t : ℝ)
      dsimp only [v]
      rw [Icc.coe_convexComb]
      have hpos := mul_pos (sub_pos.mpr hu₀1)
        (sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst))
      nlinarith only [hpos]
  obtain ⟨e, heH, _hecenter, hean, heder, hnear⟩ := hC.2 v (hregular v hv)
  let d := e.transHomeomorph (Homeomorph.subRight (e (C v : ℂ)))
  have hdsource : d.source = e.source := rfl
  have hdcoe : (d : ℂ → ℂ) = fun z => e z - e (C v : ℂ) := rfl
  have hN : ∀ᶠ u : unitInterval in 𝓝 u₀,
      (L u : ℂ) ∈ d.source ∧ (d (L u : ℂ)).im = 0 := by
    have hT := (Icc.continuous_convexComb s t).continuousAt.tendsto.eventually hnear
    filter_upwards [hT] with u hu
    refine ⟨hu.1, ?_⟩
    change (e (L u : ℂ) - e (C v : ℂ)).im = 0
    rw [Complex.sub_im]
    exact sub_eq_zero.mpr hu.2
  obtain ⟨l, r, hu₀lr, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset'
      (show ∃ l : unitInterval, l < u₀ from ⟨0, hu₀0⟩)
      (show ∃ r : unitInterval, u₀ < r from ⟨1, hu₀1⟩)).mp hN
  obtain ⟨α, hlα, hαu₀⟩ := exists_between hu₀lr.1
  obtain ⟨β, hu₀β, hβr⟩ := exists_between hu₀lr.2
  have hαβ : α ≤ β := (hαu₀.trans hu₀β).le
  have hmap (u : unitInterval) (hu : u ∈ Icc α β) :
      (L u : ℂ) ∈ d.source ∧ (d (L u : ℂ)).im = 0 :=
    hsub ⟨hlα.trans_le hu.1, hu.2.trans_lt hβr⟩
  have hfc : ContinuousOn (fun u : unitInterval => d (L u : ℂ)) (Icc α β) :=
    d.continuousOn.comp (UpperHalfPlane.continuous_coe.comp L.continuous).continuousOn
      (fun u hu => (hmap u hu).1)
  have hfi : InjOn (fun u : unitInterval => d (L u : ℂ)) (Icc α β) := by
    intro u hu w hw he
    exact hLi (UpperHalfPlane.coe_injective
      (d.injOn (hmap u hu).1 (hmap w hw).1 he))
  have hIm (u : unitInterval) (hu : u ∈ Icc α β) :
      (d (L u : ℂ)).im = (d (L α : ℂ)).im :=
    (hmap u hu).2.trans (hmap α (left_mem_Icc.mpr hαβ)).2.symm
  have hImage := leaf_image_eq_segment_of_im_const hαβ hfc hfi hIm
  rw [hchart (L.toContinuousMap u₀)]
  refine ⟨?_, d, ?_, ?_, ?_, ?_, α, β, hαu₀, hu₀β, ?_, ?_⟩
  · change upperHalf.indicator ψ (L u₀ : ℂ) ≠ 0
    rw [Set.indicator_of_mem (show (L u₀ : ℂ) ∈ upperHalf from (L u₀).im_pos)]
    exact hregular v hv
  · intro z hz
    change z ∈ (UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph
      UpperHalfPlane.coe).target
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, UpperHalfPlane.range_coe]
    exact heH (hdsource ▸ hz)
  · intro z hz
    rw [hdcoe]
    exact (hean z (hdsource ▸ hz)).sub analyticAt_const
  · change e (L u₀ : ℂ) - e (C v : ℂ) = 0
    exact sub_self _
  · intro z hz
    change deriv (d : ℂ → ℂ) z ^ 2 = upperHalf.indicator ψ z
    rw [Set.indicator_of_mem (heH (hdsource ▸ hz)), hdcoe, deriv_sub_const]
    exact heder z (hdsource ▸ hz)
  · intro u hu
    refine ⟨by trivial, ?_⟩
    exact (hmap u hu).1
  · exact hImage

end LowDimensionalTopology.Geometry.Teichmuller
