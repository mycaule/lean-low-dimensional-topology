module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticZeroEndpointRay
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth same-trace tails at actual quadratic zeros

The endpoint ray in the original ordinary coordinate has an increasing
radial parameter. Its analytic inverse gives a smooth embedded tail through
the zero, retaining the original trace and its two endpoints.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ENNReal ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- An actual embedded quadratic segment admits a smooth parametrization
of a closed tail at either zero endpoint, in its supplied ordinary normalizer. -/
theorem native_quadratic_zero_endpoint_smooth_tail
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
        ∀ first : Bool,
          let z₀ : UpperHalfPlane := if first then a else b
          ψ (z₀ : ℂ) = 0 → ∀ m : ℕ, 0 < m → ∀ ξ : ℂ → ℂ,
          AnalyticAt ℂ ξ (z₀ : ℂ) → ξ (z₀ : ℂ) = 0 → deriv ξ (z₀ : ℂ) ≠ 0 →
          (∀ᶠ z in 𝓝 (z₀ : ℂ),
            ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) →
          ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ c : ℝ → ℂ,
            ContDiffOn ℝ ∞ c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
            c 0 = (z₀ : ℂ) ∧ c 1 = (L.extend (if first then ε else 1 - ε) : ℂ) ∧
            c '' Icc 0 1 =
              (fun u : ℝ => (L.extend (if first then u else 1 - u) : ℂ)) '' Icc 0 ε := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b L hSeg first
  let z₀ : UpperHalfPlane := if first then a else b
  intro hz m hm ξ hξ hξ0 hξd hnormal
  obtain ⟨η, hη, hη1, v, hv, hray⟩ :=
    native_quadratic_zero_endpoint_ray_of_segment R q hq hp L hSeg first hz m hm ξ
      hξ hξ0 hξd hnormal
  obtain ⟨r, W, hr, _hW, _hWH, han, hξinj, _hlower⟩ :=
    native_quadratic_model_neighborhood R q hq hp z₀ m ξ hξ hξ0 hξd hnormal
  obtain ⟨hopen, hχ⟩ := psa_inverse hr hξinj
    (fun z hz => ⟨(han z hz).1, (han z hz).2.1⟩)
  let χ : ℂ → ℂ := Function.invFunOn ξ (ball (z₀ : ℂ) r)
  let clock : ℝ → ℝ := fun u => if first then u else 1 - u
  have hclock : Continuous clock := by cases first <;> dsimp [clock] <;> fun_prop
  have hclockinj : Function.Injective clock := by
    intro u w he
    cases first
    · simp only [clock, Bool.false_eq_true, ↓reduceIte] at he
      linarith only [he]
    · exact he
  have hclockmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : clock u ∈ Icc (0 : ℝ) 1 := by
    cases first
    · simp only [clock, Bool.false_eq_true, ↓reduceIte]
      constructor <;> linarith only [hu.1, hu.2]
    · exact hu
  let g : ℝ → ℂ := fun u => (L.extend (clock u) : ℂ)
  have hgc : Continuous g :=
    UpperHalfPlane.continuous_coe.comp (L.continuous_extend.comp hclock)
  have hg0 : g 0 = (z₀ : ℂ) := by cases first <;> simp [g, clock, z₀]
  have hN : {u : ℝ | g u ∈ ball (z₀ : ℂ) r} ∈ 𝓝 0 :=
    hgc.continuousAt.preimage_mem_nhds (by rw [hg0]; exact isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.mp hN
  let ε : ℝ := min η (min (d / 2) (1 / 2))
  have hε : 0 < ε := lt_min hη (lt_min (half_pos hd) (by norm_num))
  have hεη : ε ≤ η := min_le_left _ _
  have hεδ : ε < d := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hd)
  have hε1 : ε ≤ 1 := hεη.trans hη1
  have htail (u : ℝ) (hu : u ∈ Icc 0 ε) : g u ∈ ball (z₀ : ℂ) r := by
    apply hdsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact hu.2.trans_lt hεδ
  let f : ℝ → ℂ := ξ ∘ g
  have hfc : ContinuousOn f (Icc 0 ε) := by
    intro u hu
    exact ((han (g u) (ball_subset_closedBall (htail u hu))).1.continuousAt.comp
      hgc.continuousAt).continuousWithinAt
  have hfi : InjOn f (Icc 0 ε) := by
    intro u hu w hw he
    have hgw : g u = g w := hξinj
      (ball_subset_closedBall (htail u hu)) (ball_subset_closedBall (htail w hw)) he
    have huI := hclockmem u ⟨hu.1, hu.2.trans hε1⟩
    have hwI := hclockmem w ⟨hw.1, hw.2.trans hε1⟩
    have hpath := UpperHalfPlane.coe_injective hgw
    change L.extend (clock u) = L.extend (clock w) at hpath
    rw [L.extend_apply huI, L.extend_apply hwI] at hpath
    exact hclockinj (congrArg (fun t : unitInterval => (t : ℝ)) (hSeg.1 hpath))
  have hf0 : f 0 = 0 := by change ξ (g 0) = 0; rw [hg0]; exact hξ0
  have hvne : v ≠ 0 := by intro he; simp only [he, norm_zero, zero_ne_one] at hv
  let ρ : ℝ → ℝ := fun u => (f u / v).re
  have hρform (u : ℝ) (hu : u ∈ Icc 0 ε) : 0 ≤ ρ u ∧ f u = (ρ u : ℂ) * v := by
    obtain ⟨a, ha, he⟩ := hray u ⟨hu.1, hu.2.trans hεη⟩
    change f u = (a : ℂ) * v at he
    have hρ : ρ u = a := by
      dsimp only [ρ]
      rw [he, mul_div_cancel_right₀ _ hvne, Complex.ofReal_re]
    rw [hρ]
    exact ⟨ha, he⟩
  have hρ0 : ρ 0 = 0 := by simp only [ρ, hf0, zero_div, Complex.zero_re]
  have hρc : ContinuousOn ρ (Icc 0 ε) :=
    Complex.continuous_re.comp_continuousOn (hfc.div_const v)
  have hρi : InjOn ρ (Icc 0 ε) := by
    intro u hu w hw he
    apply hfi hu hw
    rw [(hρform u hu).2, (hρform w hw).2, he]
  have h0ε : (0 : ℝ) ∈ Icc 0 ε := left_mem_Icc.mpr hε.le
  have hεε : ε ∈ Icc 0 ε := right_mem_Icc.mpr hε.le
  have hρmono : StrictMonoOn ρ (Icc 0 ε) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc hε.le (by
      rw [hρ0]
      exact (hρform ε hεε).1) hρc hρi
  have hρε : 0 < ρ ε := by simpa only [hρ0] using hρmono h0ε hεε hε
  have hfε : f ε ≠ 0 := by
    intro he
    have he0 : f ε = f 0 := he.trans hf0.symm
    exact hε.ne' (hfi hεε h0ε he0)
  let A : ℝ → ℂ := fun u => (u : ℂ) * f ε
  have hpre (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ∃ t ∈ Icc 0 ε, f t = A u := by
    have htarget : u * ρ ε ∈ Icc (ρ 0) (ρ ε) := by
      rw [hρ0]
      exact ⟨mul_nonneg hu.1 hρε.le,
        (mul_le_mul_of_nonneg_right hu.2 hρε.le).trans_eq (one_mul _)⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hε.le hρc htarget
    refine ⟨t, ht, ?_⟩
    dsimp only [A]
    rw [(hρform t ht).2, he, (hρform ε hεε).2]
    push_cast
    ring
  have hAmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : A u ∈ ξ '' ball (z₀ : ℂ) r := by
    obtain ⟨t, ht, he⟩ := hpre u hu
    exact ⟨g t, htail t ht, he⟩
  have hχleft (t : ℝ) (ht : t ∈ Icc 0 ε) : χ (f t) = g t := by
    have hi := hχ (f t) ⟨g t, htail t ht, rfl⟩
    exact hξinj (ball_subset_closedBall hi.1) (ball_subset_closedBall (htail t ht)) hi.2.1
  have hχsm : ContDiffOn ℝ ∞ χ (ξ '' ball (z₀ : ℂ) r) :=
    ((show DifferentiableOn ℂ χ (ξ '' ball (z₀ : ℂ) r) from
      fun z hz => (hχ z hz).2.2.differentiableAt.differentiableWithinAt).contDiffOn
        hopen).restrict_scalars ℝ
  have hAsm : ContDiff ℝ ∞ A := by
    dsimp only [A]
    exact Complex.ofRealCLM.contDiff.mul contDiff_const
  let c : ℝ → ℂ := χ ∘ A
  refine ⟨ε, hε, hε1, c, hχsm.comp hAsm.contDiffOn hAmem, ?_, ?_, ?_, ?_⟩
  · intro u hu w hw he
    have hea := congrArg ξ he
    change ξ (χ (A u)) = ξ (χ (A w)) at hea
    rw [(hχ _ (hAmem u hu)).2.1, (hχ _ (hAmem w hw)).2.1] at hea
    exact Complex.ofReal_injective (mul_right_cancel₀ hfε hea)
  · change χ ((0 : ℂ) * f ε) = (z₀ : ℂ)
    rw [zero_mul, ← hf0, hχleft 0 h0ε, hg0]
  · change χ ((1 : ℂ) * f ε) = g ε
    rw [one_mul, hχleft ε hεε]
  · change c '' Icc (0 : ℝ) 1 = g '' Icc 0 ε
    apply Subset.antisymm
    · rintro z ⟨u, hu, rfl⟩
      obtain ⟨t, ht, he⟩ := hpre u hu
      refine ⟨t, ht, ?_⟩
      change g t = χ (A u)
      rw [← he, hχleft t ht]
    · rintro z ⟨t, ht, rfl⟩
      have hu : ρ t / ρ ε ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (hρform t ht).1 hρε.le,
          (div_le_one hρε).mpr (hρmono.monotoneOn ht hεε ht.2)⟩
      refine ⟨ρ t / ρ ε, hu, ?_⟩
      have he : A (ρ t / ρ ε) = f t := by
        dsimp only [A]
        rw [(hρform ε hεε).2, (hρform t ht).2, Complex.ofReal_div]
        have hρne : (ρ ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρε.ne'
        field_simp [hρne]
      change χ (A (ρ t / ρ ε)) = g t
      rw [he, hχleft t ht]

end LowDimensionalTopology.Geometry.Teichmuller
