module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticFiniteMinimumSubpath
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticRegularSmoothArc
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticZeroSmoothArc

/-!
# Small smooth zero tails of the actual quadratic minimum

Restrict the same minimum to its first or last quarter. Its zero-free
interior is an actual quadratic segment. The existing natural-chart theorem
supplies the original normalizer, and the proved zero-tail construction gives
a smooth arc with exactly the original tail trace and length of parameter at
most one quarter. No normal coordinate is assumed as new input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ENNReal ContDiff Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem smallTail_native_chartAt_fun (x : UpperHalfPlane) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    (chartAt ℂ x : UpperHalfPlane → ℂ) = UpperHalfPlane.coe := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  have hx := chart_mem_atlas ℂ x
  change chartAt ℂ x ∈ ({UpperHalfPlane.ofComplex.symm} :
    Set (OpenPartialHomeomorph UpperHalfPlane ℂ)) at hx
  rw [Set.mem_singleton_iff.mp hx]
  rfl

/-- At either zero endpoint of a zero-free-interior actual minimum there
is a smooth embedded original tail of at most a quarter of its parameter
interval. The required normalizer is constructed from the same differential. -/
theorem native_quadratic_minimum_zero_endpoint_small_smooth_tail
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
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) L < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) L ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        NativePathHasNoPause L →
        (∀ u : unitInterval, 0 < (u : ℝ) → (u : ℝ) < 1 → ψ (L u : ℂ) ≠ 0) →
        ∀ first : Bool,
          let z₀ : UpperHalfPlane := if first then a else b
          ψ (z₀ : ℂ) = 0 →
          ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∃ c : ℝ → ℂ,
            ContDiffOn ℝ ∞ c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
            c 0 = (z₀ : ℂ) ∧ c 1 = (L.extend (if first then ε else 1 - ε) : ℂ) ∧
            c '' Icc 0 1 =
              (fun u : ℝ => (L.extend (if first then u else 1 - u) : ℂ)) '' Icc 0 ε := by
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.t2Space
  let := upperHalfNativeSurface.connectedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b L hfinite hmin hclock hfree first
  let z₀ : UpperHalfPlane := if first then a else b
  intro hz
  have hzero0 : ψ (z₀ : ℂ) = 0 := hz
  let s : unitInterval := if first then 0 else ⟨3 / 4, by norm_num⟩
  let t : unitInterval := if first then ⟨1 / 4, by norm_num⟩ else 1
  have hst : s < t := by
    cases first
    · simp only [s, t, Bool.false_eq_true, ↓reduceIte]
      change (3 : ℝ) / 4 < 1
      norm_num
    · simp only [s, t, ↓reduceIte]
      change (0 : ℝ) < 1 / 4
      norm_num
  let B := L.subpath s t
  obtain ⟨hBfinite, hBmin⟩ := quadratic_finite_minimum_subpath
    L hfinite hmin s t hst
  have hBclock : NativePathHasNoPause B := hclock.subpath s t hst
  have hBfree (u : unitInterval) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
      ψ (B u : ℂ) ≠ 0 := by
    let v := Icc.convexComb s t u
    have hsv : (s : ℝ) < (v : ℝ) := by
      dsimp only [v]
      rw [Icc.coe_convexComb]
      have hpos := mul_pos hu0 (sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst))
      nlinarith only [hpos]
    have hvt : (v : ℝ) < (t : ℝ) := by
      dsimp only [v]
      rw [Icc.coe_convexComb]
      have hpos := mul_pos (sub_pos.mpr hu1)
        (sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst))
      nlinarith only [hpos]
    exact hfree v (s.property.1.trans_lt hsv) (hvt.trans_le t.property.2)
  have hBseg := native_quadratic_minimum_isQuadraticSegment_of_zero_free
    R q hq hp B hBfinite hBmin hBclock hBfree
  have hqne : (q : X → ℂ → ℂ) ≠ 0 := fun hzero => hq (Subtype.ext hzero)
  obtain ⟨z, hzH, hψz⟩ := utm_liftQD_ne q.property hqne hp
  have hqHne : (qH : UpperHalfPlane → ℂ → ℂ) ≠ 0 := by
    intro hzero
    have he : (qH : UpperHalfPlane → ℂ → ℂ) ⟨z, hzH⟩ z = 0 :=
      congrFun (congrFun hzero ⟨z, hzH⟩) z
    change upperHalf.indicator ψ z = 0 at he
    rw [Set.indicator_of_mem hzH] at he
    exact hψz he
  obtain ⟨m, ξ, hξ, hξ0, hξd, hform⟩ := s25e_natural_chart qH.property hqHne z₀
  rw [smallTail_native_chartAt_fun z₀] at hξ hξ0 hξd hform
  have hnormal : ∀ᶠ z in 𝓝 (z₀ : ℂ),
      ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2 := by
    change ∀ᶠ z in 𝓝 (z₀ : ℂ),
      upperHalf.indicator ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2 at hform
    filter_upwards [hform, isOpen_upperHalf.mem_nhds z₀.im_pos] with z hzform hzupper
    simpa only [Set.indicator_of_mem hzupper] using hzform
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exfalso
      have hsq : ψ (z₀ : ℂ) = deriv ξ (z₀ : ℂ) ^ 2 := by
        simpa [hm] using hnormal.self_of_nhds
      exact (pow_ne_zero 2 hξd) (hsq.symm.trans hzero0)
    · exact hm
  have hend : (if first then L s else L t) = z₀ := by
    cases first <;> simp [s, t, z₀]
  have hzeroB : ψ (((if first then L s else L t) : UpperHalfPlane) : ℂ) = 0 := by
    rw [hend]
    exact hzero0
  obtain ⟨e, he, he1, c, hc, hci, hc0, hc1, hctrace⟩ :=
    native_quadratic_zero_endpoint_smooth_tail R q hq hp B hBseg first hzeroB m hm ξ
      (by simpa only [hend] using hξ) (by simpa only [hend] using hξ0)
      (by simpa only [hend] using hξd) (by simpa only [hend] using hnormal)
  let clock : ℝ → ℝ := fun u => if first then u else 1 - u
  have hclockmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : clock u ∈ Icc (0 : ℝ) 1 := by
    cases first
    · simp only [clock, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
      constructor <;> linarith only [hu.1, hu.2]
    · exact hu
  have hBclockEq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      B.extend (clock u) = L.extend (clock (u / 4)) := by
    let v : unitInterval := Icc.convexComb s t ⟨clock u, hclockmem u hu⟩
    have hv : (v : ℝ) = clock (u / 4) := by
      dsimp only [v]
      rw [Icc.coe_convexComb]
      cases first <;> dsimp [clock, s, t] <;> ring
    have hvI : clock (u / 4) ∈ Icc (0 : ℝ) 1 := by rw [← hv]; exact v.property
    rw [B.extend_apply (hclockmem u hu), L.extend_apply hvI]
    change L v = L ⟨clock (u / 4), hvI⟩
    exact congrArg L (Subtype.ext hv)
  have hequarter : e / 4 ≤ (1 : ℝ) / 4 :=
    div_le_div_of_nonneg_right he1 (by norm_num)
  refine ⟨e / 4, div_pos he (by norm_num), hequarter, c, hc, hci, ?_, ?_, ?_⟩
  · simpa only [hend] using hc0
  · change c 1 = (L.extend (clock (e / 4)) : ℂ)
    exact hc1.trans (congrArg UpperHalfPlane.coe (hBclockEq e ⟨he.le, he1⟩))
  · change c '' Icc (0 : ℝ) 1 =
      (fun u : ℝ => (L.extend (clock u) : ℂ)) '' Icc 0 (e / 4)
    rw [hctrace]
    apply Set.Subset.antisymm
    · rintro z ⟨u, hu, rfl⟩
      refine ⟨u / 4,
        ⟨div_nonneg hu.1 (by norm_num), div_le_div_of_nonneg_right hu.2 (by norm_num)⟩, ?_⟩
      exact (congrArg UpperHalfPlane.coe (hBclockEq u ⟨hu.1, hu.2.trans he1⟩)).symm
    · rintro z ⟨u, hu, rfl⟩
      have h4u : 4 * u ∈ Icc (0 : ℝ) e := by
        constructor <;> linarith only [hu.1, hu.2]
      refine ⟨4 * u, h4u, ?_⟩
      have hcancel : 4 * u / 4 = u := by ring
      simpa only [hcancel] using
        congrArg UpperHalfPlane.coe (hBclockEq (4 * u) ⟨h4u.1, h4u.2.trans he1⟩)

end LowDimensionalTopology.Geometry.Teichmuller
