module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleTransitions
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AxisReflectionCommutation

/-!
# The analytic double of an original geodesic-boundary input

The literal sheet involution gives the actual transition reflection rule.
Agreement with the positive analytic GL action extends to axis points by
continuity. Two genuine axis images force commutation with reflection, so
the same action crosses the seam. The resulting complex charts constitute
a constructed Riemann atlas on the same complete metric double. It is
Hausdorff and connected, and its positive interior inclusion is analytic
for the given original atlas. No compatibility or extension certificate is
assumed; identifying a global complete hyperbolic model remains separate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology Filter
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S]

/-- The actual involution exchanges the two copies and fixes every glued boundary point. -/
def boundaryDoubleSheetSwap (B : Set S) : BoundaryDouble S B ≃ₜ BoundaryDouble S B := by
  let e : Bool ≃ₜ Bool :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  apply Homeomorph.Quotient.congr (e.prodCongr (Homeomorph.refl S))
  intro p q
  change (p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 ∈ B)) ↔
    (p.2 = q.2 ∧ ((!p.1) = (!q.1) ∨ p.2 ∈ B))
  constructor
  · rintro ⟨h, hb | hB⟩
    · exact ⟨h, Or.inl (congrArg Bool.not hb)⟩
    · exact ⟨h, Or.inr hB⟩
  · rintro ⟨h, hb | hB⟩
    · exact ⟨h, Or.inl (by simpa only [Bool.not_not] using congrArg Bool.not hb)⟩
    · exact ⟨h, Or.inr hB⟩

theorem boundaryDoubleSheetSwap_base (B : Set S) (x : BoundaryDouble S B) :
    boundaryDoubleBase (boundaryDoubleSheetSwap B x) = boundaryDoubleBase x := by
  induction x using Quotient.inductionOn with
  | h x => rfl

variable {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

theorem OriginalGeodesicBoundaryInput.doubleChart_sheetSwap_mem
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (x : BoundaryDouble S (U : Set S)ᶜ)
    (hx : x ∈ (input.doubleChart e he hne).source) :
    boundaryDoubleSheetSwap (U : Set S)ᶜ x ∈ (input.doubleChart e he hne).source := by
  rw [input.doubleChart_source] at hx ⊢
  change boundaryDoubleBase (boundaryDoubleSheetSwap (U : Set S)ᶜ x) ∈ e.source
  rw [boundaryDoubleSheetSwap_base]
  exact hx

theorem OriginalGeodesicBoundaryInput.doubleChart_sheetSwap
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (x : BoundaryDouble S (U : Set S)ᶜ)
    (hx : x ∈ (input.doubleChart e he hne).source) :
    input.doubleChart e he hne (boundaryDoubleSheetSwap (U : Set S)ᶜ x) =
      UpperHalfPlane.J • input.doubleChart e he hne x := by
  induction x using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨b, x⟩
    rw [input.doubleChart_source] at hx
    have hxe : x ∈ e.source := hx
    change input.doubleChart e he hne
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (!b, x)) = _
    rw [input.doubleChart_apply e he hne (!b) x hxe,
      input.doubleChart_apply e he hne b x hxe]
    cases b
    · exact (originalHalfPlane_reflection_reflection _).symm
    · rfl

theorem OriginalGeodesicBoundaryInput.doubleTransition_reflection
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) (z : ℍ)
    (hz : z ∈ (input.doubleTransition e he hne f hf hnf).source) :
    UpperHalfPlane.J • z ∈ (input.doubleTransition e he hne f hf hnf).source ∧
      input.doubleTransition e he hne f hf hnf (UpperHalfPlane.J • z) =
        UpperHalfPlane.J • input.doubleTransition e he hne f hf hnf z := by
  let E := input.doubleChart e he hne
  let F := input.doubleChart f hf hnf
  let x := E.symm z
  let sx := boundaryDoubleSheetSwap (U : Set S)ᶜ x
  change z ∈ E.target ∧ x ∈ F.source at hz
  have hxE : x ∈ E.source := E.map_target hz.1
  have hsE : sx ∈ E.source := input.doubleChart_sheetSwap_mem e he hne x hxE
  have hsF : sx ∈ F.source := input.doubleChart_sheetSwap_mem f hf hnf x hz.2
  have hEs : E sx = UpperHalfPlane.J • z := by
    have h := input.doubleChart_sheetSwap e he hne x hxE
    rw [E.right_inv hz.1] at h
    exact h
  have hinv : E.symm (UpperHalfPlane.J • z) = sx := by rw [← hEs, E.left_inv hsE]
  constructor
  · change UpperHalfPlane.J • z ∈ E.target ∧ E.symm (UpperHalfPlane.J • z) ∈ F.source
    exact ⟨hEs ▸ E.map_source hsE, hinv.symm ▸ hsF⟩
  · change F (E.symm (UpperHalfPlane.J • z)) = UpperHalfPlane.J • F x
    rw [hinv]
    exact input.doubleChart_sheetSwap f hf hnf x hz.2

theorem OriginalGeodesicBoundaryInput.doubleTransition_axis
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) (z : ℍ)
    (hz : z ∈ (input.doubleTransition e he hne f hf hnf).source) (hz₀ : z.re = 0) :
    (input.doubleTransition e he hne f hf hnf z).re = 0 := by
  have h := (input.doubleTransition_reflection e he hne f hf hnf z hz).2
  rw [originalHalfPlane_reflection_fixed z hz₀] at h
  have hr := congrArg UpperHalfPlane.re h
  rw [originalHalfPlane_reflection_re] at hr
  linarith

/-- Continuous agreement on the genuine positive part extends to every axis point
of the same actual open transition source. -/
theorem halfPlane_eq_at_axis_of_eq_positive
    (T : OpenPartialHomeomorph ℍ ℍ) (g : GL (Fin 2) ℝ)
    (hg : ∀ z ∈ T.source, 0 < z.re → g • z = T z)
    (a : ℍ) (ha : a ∈ T.source) (ha₀ : a.re = 0) : g • a = T a := by
  let C : ℝ → ℍ := fun t => ⟨(a : ℂ) + t, by simpa using a.im_pos⟩
  have hC : Continuous C := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : ℝ => (a : ℂ) + t)
    fun_prop
  have hC₀ : C 0 = a := by apply UpperHalfPlane.ext; simp [C]
  have ht : Tendsto C (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have h : Tendsto C (𝓝[>] (0 : ℝ)) (𝓝 (C 0)) :=
      (hC.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [hC₀] at h
  have hgT := (Hyperbolic.realGL_isometry g).continuous.continuousAt.tendsto.comp ht
  have hTT := (T.continuousAt ha).tendsto.comp ht
  have heq : (fun t : ℝ => g • C t) =ᶠ[𝓝[>] (0 : ℝ)] (fun t : ℝ => T (C t)) := by
    filter_upwards [ht.eventually (T.open_source.mem_nhds ha), self_mem_nhdsWithin]
      with t htT htpos
    apply hg (C t) htT
    change 0 < a.re + t
    rw [ha₀, zero_add]
    exact htpos
  exact tendsto_nhds_unique hgT (hTT.congr' heq.symm)

theorem exists_ne_axis_mem_open (V : Set ℍ) (hV : IsOpen V)
    (a : ℍ) (ha : a ∈ V) (ha₀ : a.re = 0) :
    ∃ b : ℍ, b ∈ V ∧ b.re = 0 ∧ a ≠ b := by
  let C : ℝ → ℍ := fun t => ⟨(Real.exp t : ℂ) * (a : ℂ), by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (Real.exp_pos t) a.im_pos⟩
  have hC : Continuous C := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : ℝ => (Real.exp t : ℂ) * (a : ℂ))
    fun_prop
  have hC₀ : C 0 = a := by apply UpperHalfPlane.ext; simp [C]
  have hpre : C ⁻¹' V ∈ 𝓝 (0 : ℝ) := by
    apply hC.continuousAt.preimage_mem_nhds
    rw [hC₀]
    exact hV.mem_nhds ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have ht : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
    linarith
  refine ⟨C (r / 2), hball ht, ?_, ?_⟩
  · have haC : (a : ℂ).re = 0 := ha₀
    change ((Real.exp (r / 2) : ℂ) * (a : ℂ)).re = 0
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, haC, mul_zero]
  · intro he
    have him := congrArg UpperHalfPlane.im he
    change (a : ℂ).im = ((Real.exp (r / 2) : ℂ) * (a : ℂ)).im at him
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    have hExp : Real.exp (r / 2) = 1 := by
      apply mul_right_cancel₀ (ne_of_gt (show 0 < (a : ℂ).im from a.im_pos))
      simpa only [one_mul] using him.symm
    have ht₀ : r / 2 = 0 := Real.exp_injective (hExp.trans Real.exp_zero.symm)
    linarith



theorem exists_positive_re_mem_open (V : Set ℍ) (hV : IsOpen V)
    (a : ℍ) (ha : a ∈ V) (ha₀ : a.re = 0) : ∃ b ∈ V, 0 < b.re := by
  let C : ℝ → ℍ := fun t => ⟨(a : ℂ) + t, by simpa using a.im_pos⟩
  have hC : Continuous C := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : ℝ => (a : ℂ) + t)
    fun_prop
  have hC₀ : C 0 = a := by apply UpperHalfPlane.ext; simp [C]
  have hpre : C ⁻¹' V ∈ 𝓝 (0 : ℝ) := by
    apply hC.continuousAt.preimage_mem_nhds
    rw [hC₀]
    exact hV.mem_nhds ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have ht : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
    linarith
  refine ⟨C (r / 2), hball ht, ?_⟩
  change 0 < a.re + r / 2
  rw [ha₀, zero_add]
  positivity

/-- An actual seam overlap produces the same globally analytic GL isometry
on its whole open transition source, using the two genuine axis images. -/
theorem OriginalGeodesicBoundaryInput.doubleTransition_exists_analytic_realGL_of_axis
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) (a : ℍ)
    (ha : a ∈ (input.doubleTransition e he hne f hf hnf).source) (ha₀ : a.re = 0) :
    ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧
      RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
        (fun z : ℍ => g • z) ∧
      ∀ z ∈ (input.doubleTransition e he hne f hf hnf).source,
        g • z = input.doubleTransition e he hne f hf hnf z := by
  let T := input.doubleTransition e he hne f hf hnf
  obtain ⟨p, hp, hpp⟩ := exists_positive_re_mem_open T.source T.open_source a ha ha₀
  have hpos : (T.source ∩ {z : ℍ | 0 < z.re}).Nonempty := ⟨p, hp, hpp⟩
  obtain ⟨g, hdet, hGA, hg⟩ :=
    input.doubleTransition_exists_analytic_realGL_positive_part e he hne f hf hnf hpos
  obtain ⟨b, hb, hb₀, hab⟩ := exists_ne_axis_mem_open T.source T.open_source a ha ha₀
  have hga := halfPlane_eq_at_axis_of_eq_positive T g hg a ha ha₀
  have hgb := halfPlane_eq_at_axis_of_eq_positive T g hg b hb hb₀
  have hga₀ : (g • a : ℍ).re = 0 := by
    rw [hga]
    exact input.doubleTransition_axis e he hne f hf hnf a ha ha₀
  have hgb₀ : (g • b : ℍ).re = 0 := by
    rw [hgb]
    exact input.doubleTransition_axis e he hne f hf hnf b hb hb₀
  have hcomm := Hyperbolic.realGL_axisReflection_commute_of_two_axis_images g ha₀ hb₀ hab hga₀ hgb₀
  refine ⟨g, hdet, hGA, ?_⟩
  intro z hz
  rcases lt_trichotomy z.re 0 with hneg | hzero | hpositive
  · have hJ := input.doubleTransition_reflection e he hne f hf hnf z hz
    have hJpos : 0 < (UpperHalfPlane.J • z).re := by
      rw [originalHalfPlane_reflection_re]
      linarith
    apply MulAction.injective UpperHalfPlane.J
    change UpperHalfPlane.J • (g • z) = UpperHalfPlane.J • input.doubleTransition e he hne f hf hnf z
    rw [← hcomm z, hg (UpperHalfPlane.J • z) hJ.1 hJpos]
    exact hJ.2
  · exact halfPlane_eq_at_axis_of_eq_positive T g hg z hz hzero
  · exact hg z hz hpositive



/-- Every actual overlap, including its seam, is analytic in a neighbourhood
of each point of the full doubled-chart transition source. -/
theorem OriginalGeodesicBoundaryInput.doubleTransition_contMDiffAt
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) (a : ℍ)
    (ha : a ∈ (input.doubleTransition e he hne f hf hnf).source) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (input.doubleTransition e he hne f hf hnf) a := by
  let T := input.doubleTransition e he hne f hf hnf
  rcases lt_trichotomy a.re 0 with hneg | hzero | hpos
  · have hJa := input.doubleTransition_reflection e he hne f hf hnf a ha
    have hJap : 0 < (UpperHalfPlane.J • a).re := by
      rw [originalHalfPlane_reflection_re]
      linarith
    have hnePos : (T.source ∩ {z : ℍ | 0 < z.re}).Nonempty := ⟨UpperHalfPlane.J • a, hJa.1, hJap⟩
    obtain ⟨g, hdet, _hGA, hg⟩ :=
      input.doubleTransition_exists_analytic_realGL_positive_part e he hne f hf hnf hnePos
    let k := UpperHalfPlane.J * g * UpperHalfPlane.J
    have hkpos : 0 < k.det.val := by
      simpa only [k, map_mul, Units.val_mul, UpperHalfPlane.det_J, Units.val_neg, Units.val_one,
        neg_one_mul, mul_neg_one, neg_neg] using hdet
    have hkA := riemannAnalyticMap_of_contMDiff_ofManifold
      (LiZhongQC.k22u_mdifferentiable_contMDiff (UpperHalfPlane.mdifferentiable_smul hkpos))
    have heq : (T : ℍ → ℍ) =ᶠ[𝓝 a] (fun z : ℍ => k • z) := by
      filter_upwards [(T.open_source.inter (isOpen_lt UpperHalfPlane.continuous_re continuous_const)).mem_nhds
        (show a ∈ T.source ∩ {z : ℍ | z.re < 0} from ⟨ha, hneg⟩)] with z hz
      have hJz := input.doubleTransition_reflection e he hne f hf hnf z hz.1
      have hJzp : 0 < (UpperHalfPlane.J • z).re := by
        rw [originalHalfPlane_reflection_re]
        exact neg_pos.mpr (show z.re < 0 from hz.2)
      symm
      dsimp only [k]
      rw [mul_smul, mul_smul]
      rw [hg (UpperHalfPlane.J • z) hJz.1 hJzp, hJz.2, originalHalfPlane_reflection_reflection]
    exact hkA.contMDiff_ofManifold.contMDiffAt.congr_of_eventuallyEq heq
  · obtain ⟨g, _hdet, hGA, hg⟩ :=
      input.doubleTransition_exists_analytic_realGL_of_axis e he hne f hf hnf a ha hzero
    have heq : (T : ℍ → ℍ) =ᶠ[𝓝 a] (fun z : ℍ => g • z) :=
      Filter.eventually_of_mem (T.open_source.mem_nhds ha) (fun z hz => (hg z hz).symm)
    exact hGA.contMDiff_ofManifold.contMDiffAt.congr_of_eventuallyEq heq
  · have hnePos : (T.source ∩ {z : ℍ | 0 < z.re}).Nonempty := ⟨a, ha, hpos⟩
    obtain ⟨g, _hdet, hGA, hg⟩ :=
      input.doubleTransition_exists_analytic_realGL_positive_part e he hne f hf hnf hnePos
    have heq : (T : ℍ → ℍ) =ᶠ[𝓝 a] (fun z : ℍ => g • z) := by
      filter_upwards [(T.open_source.inter (isOpen_lt continuous_const UpperHalfPlane.continuous_re)).mem_nhds
        (show a ∈ T.source ∩ {z : ℍ | 0 < z.re} from ⟨ha, hpos⟩)] with z hz
      exact (hg z hz.1 hz.2).symm
    exact hGA.contMDiff_ofManifold.contMDiffAt.congr_of_eventuallyEq heq

def OriginalGeodesicBoundaryInput.doubleComplexChart
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) : OpenPartialHomeomorph (BoundaryDouble S (U : Set S)ᶜ) ℂ :=
  (input.doubleChart e he hne).trans UpperHalfPlane.ofComplex.symm

theorem OriginalGeodesicBoundaryInput.doubleComplexChart_source
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) :
    (input.doubleComplexChart e he hne).source = (input.doubleChart e he hne).source := by
  change (input.doubleChart e he hne).source ∩
    (input.doubleChart e he hne) ⁻¹' (Set.univ : Set ℍ) = _
  simp only [Set.preimage_univ, Set.inter_univ]

theorem OriginalGeodesicBoundaryInput.doubleComplexTransition_analytic
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) :
    AnalyticOnNhd ℂ ((input.doubleComplexChart e he hne).symm.trans
      (input.doubleComplexChart f hf hnf))
      ((input.doubleComplexChart e he hne).symm.trans (input.doubleComplexChart f hf hnf)).source := by
  intro z hz
  let E := input.doubleChart e he hne
  let F := input.doubleChart f hf hnf
  let T := input.doubleTransition e he hne f hf hnf
  change (z ∈ UpperHalfPlane.ofComplex.source ∧ UpperHalfPlane.ofComplex z ∈ E.target) ∧
    (E.symm (UpperHalfPlane.ofComplex z) ∈ F.source ∧
      F (E.symm (UpperHalfPlane.ofComplex z)) ∈ UpperHalfPlane.ofComplex.target) at hz
  have hzim : 0 < z.im := by
    have hcoe : ((UpperHalfPlane.ofComplex z : ℍ) : ℂ) = z :=
      UpperHalfPlane.ofComplex.left_inv hz.1.1
    rw [← hcoe]
    exact (UpperHalfPlane.ofComplex z).im_pos
  have hzT : UpperHalfPlane.ofComplex z ∈ T.source := ⟨hz.1.2, hz.2.1⟩
  have hT := input.doubleTransition_contMDiffAt e he hne f hf hnf (UpperHalfPlane.ofComplex z) hzT
  have hcoe := (UpperHalfPlane.contMDiff_coe (n := ω)).contMDiffAt.comp (UpperHalfPlane.ofComplex z) hT
  have hcomp := hcoe.comp z (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) hzim)
  change AnalyticAt ℂ (fun w : ℂ => ((T (UpperHalfPlane.ofComplex w) : ℍ) : ℂ)) z
  exact (contMDiffAt_iff_contDiffAt.mp hcomp).analyticAt

/-- The original input itself constructs the analytic atlas on its same literal
retained-boundary double, with no compatibility field left as an assumption. -/
def OriginalGeodesicBoundaryInput.doubleAtlas : RiemannAtlas (BoundaryDouble S (U : Set S)ᶜ) where
  charts := {c | ∃ (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty), c = input.doubleComplexChart e he hne}
  cover x := by
    obtain ⟨e, he, hne, hx⟩ := input.doubleChart_cover x
    exact ⟨input.doubleComplexChart e he hne, ⟨e, he, hne, rfl⟩,
      (input.doubleComplexChart_source e he hne).symm ▸ hx⟩
  compatible c hc d hd := by
    obtain ⟨e, he, hne, rfl⟩ := hc
    obtain ⟨f, hf, hnf, rfl⟩ := hd
    exact input.doubleComplexTransition_analytic e he hne f hf hnf



include input in
theorem OriginalGeodesicBoundaryInput.double_t2Space :
    T2Space (BoundaryDouble S (U : Set S)ᶜ) := by
  let := input.doubleMetric
  infer_instance

include input in
theorem OriginalGeodesicBoundaryInput.double_connectedSpace :
    ConnectedSpace (BoundaryDouble S (U : Set S)ᶜ) := by
  let := input.connected
  let q₁ : S → BoundaryDouble S (U : Set S)ᶜ :=
    fun x => Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, x)
  let q₂ : S → BoundaryDouble S (U : Set S)ᶜ :=
    fun x => Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (false, x)
  have hq₁ : Continuous q₁ := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  have hq₂ : Continuous q₂ := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x, hx⟩ := input.boundary_nonempty
  have hglue : q₁ x = q₂ x := Quotient.sound ⟨rfl, Or.inr hx⟩
  have hmeet : (range q₁ ∩ range q₂).Nonempty := ⟨q₁ x, ⟨x, rfl⟩, x, hglue.symm⟩
  have hconn : IsConnected (range q₁ ∪ range q₂) :=
    (isConnected_range hq₁).union hmeet (isConnected_range hq₂)
  have hcover : range q₁ ∪ range q₂ = univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    induction z using Quotient.inductionOn with
    | h z =>
      rcases z with ⟨b, x⟩
      cases b
      · exact Or.inr ⟨x, rfl⟩
      · exact Or.inl ⟨x, rfl⟩
  exact connectedSpace_iff_univ.mpr (hcover ▸ hconn)

/-- The supplied original input constructs a genuine Hausdorff connected complex
surface on its same literal boundary double. -/
def OriginalGeodesicBoundaryInput.doubleRiemannSurface :
    RiemannSurface (BoundaryDouble S (U : Set S)ᶜ) where
  toRiemannAtlas := input.doubleAtlas
  t2Space := input.double_t2Space
  connectedSpace := input.double_connectedSpace



/-- The original complex interior maps analytically into the actual constructed
double atlas by its original positive-sheet inclusion. -/
theorem OriginalGeodesicBoundaryInput.doubleInteriorSheet_analytic :
    RiemannAnalyticMap A input.doubleAtlas (boundaryDoubleInteriorSheet U true) := by
  let := A.toChartedSpace
  let := A.isManifold
  rw [riemannAnalyticMap_iff_locally]
  refine ⟨(boundaryDoubleInteriorSheet_isOpenEmbedding U true).continuous, ?_⟩
  intro u
  obtain ⟨e, he, hue⟩ := input.cover u.val
  have hne : e.source.Nonempty := ⟨u.val, hue⟩
  obtain ⟨a, ha, hua⟩ := A.cover u
  let c := input.doubleComplexChart e he hne
  have huc : boundaryDoubleInteriorSheet U true u ∈ c.source := by
    rw [input.doubleComplexChart_source, input.doubleChart_source]
    exact hue
  have hC := (input.analytic e he).contMDiffAt
    ((e.open_source.preimage continuous_subtype_val).mem_nhds hue)
  have hmax : a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω U :=
    (contDiffGroupoid ω 𝓘(ℂ)).subset_maximalAtlas ha
  have hai := contMDiffAt_symm_of_mem_maximalAtlas hmax (a.map_source hua)
  have hC' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun v : U => ((e v.val).val : ℂ)) (a.symm (a u)) := by
    rw [a.left_inv hua]
    exact hC
  have hcomp := hC'.comp (a u) hai
  have hcoord : AnalyticAt ℂ ((fun v : U => ((e v.val).val : ℂ)) ∘ a.symm) (a u) :=
    (contMDiffAt_iff_contDiffAt.mp hcomp).analyticAt
  have hnear : ∀ᶠ w in 𝓝 (a u), (a.symm w).val ∈ e.source := by
    have hmem : (Subtype.val ⁻¹' e.source : Set U) ∈ 𝓝 (a.symm (a u)) := by
      rw [a.left_inv hua]
      exact (e.open_source.preimage continuous_subtype_val).mem_nhds hue
    exact (a.continuousAt_symm (a.map_source hua)).tendsto.eventually hmem
  refine ⟨a, ha, hua, c, ⟨e, he, hne, rfl⟩, huc, hcoord.congr ?_⟩
  filter_upwards [hnear] with w hw
  change ((e (a.symm w).val).val : ℂ) =
    ((input.doubleChart e he hne (boundaryDoubleInteriorSheet U true (a.symm w)) : ℍ) : ℂ)
  exact (congrArg (fun z : ℍ => (z : ℂ))
    (input.doubleChart_apply e he hne true (a.symm w).val hw)).symm

end LowDimensionalTopology.Geometry.Surfaces
