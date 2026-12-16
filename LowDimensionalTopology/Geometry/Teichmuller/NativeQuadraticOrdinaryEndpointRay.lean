module

public import LowDimensionalTopology.Geometry.Teichmuller.ComplexLocallyStraightArc
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticSegmentModelIntegrals

/-!
# The ordinary endpoint ray of the supplied native quadratic segment

The coordinate and the parameter are the ones in the original contract.
Natural-coordinate uniqueness transports the supplied interior straight
images into the endpoint coordinate. A finite planar argument then gives
one positive ray on a short closed tail. No nonzero-speed hypothesis is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric AffineSubspace
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem ordinaryEndpoint_native_chartAt_fun (x : UpperHalfPlane) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    (chartAt ℂ x : UpperHalfPlane → ℂ) = UpperHalfPlane.coe := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  have hx := chart_mem_atlas ℂ x
  change chartAt ℂ x ∈ ({UpperHalfPlane.ofComplex.symm} :
    Set (OpenPartialHomeomorph UpperHalfPlane ℂ)) at hx
  rw [Set.mem_singleton_iff.mp hx]
  rfl

private theorem complex_affine_image_mem_line {A B z : ℂ}
    (hz : z ∈ segment ℝ A B) (s c : ℂ) :
    s * z + c ∈ line[ℝ, s * A + c, s * B + c] := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨r, _, rfl⟩ := hz
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨r, ?_⟩
  simp only [AffineMap.lineMap_apply_module', Complex.real_smul]
  ring

/-- The same original embedded quadratic segment has a positive-ray tail in
the supplied ordinary natural coordinate at either regular endpoint. -/
theorem native_quadratic_ordinary_endpoint_ray_of_segment :
  ∀ {X : Type*} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (_hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X},
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p,
      let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ
        (utm_liftQD_differentiableOn q.property _hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
        ∀ first : Bool,
          let z₀ : UpperHalfPlane := if first then a else b
          ψ (z₀ : ℂ) ≠ 0 → ∀ ξ : ℂ → ℂ,
            AnalyticAt ℂ ξ (z₀ : ℂ) → ξ (z₀ : ℂ) = 0 →
            deriv ξ (z₀ : ℂ) ≠ 0 →
            (∀ᶠ z in 𝓝 (z₀ : ℂ), deriv ξ z ^ 2 = ψ z) →
            ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ v : ℂ, ‖v‖ = 1 ∧
              ∀ u ∈ Icc (0 : ℝ) ε, ∃ ρ : ℝ, 0 ≤ ρ ∧
                ξ (L.extend (if first then u else 1 - u) : ℂ) = (ρ : ℂ) * v := by
  classical
  intro X _ R q hq Γ p
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b L hSeg first
  let z₀ : UpperHalfPlane := if first then a else b
  intro _hz ξ hξ hξ0 hξd hξψ
  have hnormal : ∀ᶠ z in 𝓝 (z₀ : ℂ),
      ψ z = (((0 : ℕ) + 2 : ℂ) / 2) ^ 2 * ξ z ^ 0 * deriv ξ z ^ 2 := by
    filter_upwards [hξψ] with z hz
    norm_num
    exact hz.symm
  obtain ⟨r, W, hr, _hW, _hsub, han, hξinj, _hlower⟩ :=
    native_quadratic_model_neighborhood R q hq hp z₀ 0 ξ hξ hξ0 hξd hnormal
  let clock : ℝ → ℝ := fun u => if first then u else 1 - u
  have hclock : Continuous clock := by
    cases first <;> dsimp [clock] <;> fun_prop
  have hclockinj : Function.Injective clock := by
    intro u v huv
    cases first
    · simp only [clock, Bool.false_eq_true, ↓reduceIte] at huv
      linarith
    · exact huv
  have hclock_mem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : clock u ∈ Icc (0 : ℝ) 1 := by
    cases first
    · simp only [clock, Bool.false_eq_true, ↓reduceIte]
      constructor <;> linarith [hu.1, hu.2]
    · exact hu
  let g : ℝ → ℂ := fun u => (L.extend (clock u) : ℂ)
  have hgc : Continuous g :=
    UpperHalfPlane.continuous_coe.comp (L.continuous_extend.comp hclock)
  have hg0 : g 0 = (z₀ : ℂ) := by
    cases first <;> simp [g, clock, z₀]
  have hN : {u : ℝ | g u ∈ ball (z₀ : ℂ) r} ∈ 𝓝 0 :=
    hgc.continuousAt.preimage_mem_nhds (by
      rw [hg0]
      exact isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hN
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have htail (u : ℝ) (hu : u ∈ Icc 0 ε) : g u ∈ ball (z₀ : ℂ) r := by
    apply hδball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact hu.2.trans_lt hεδ
  let f : ℝ → ℂ := fun u => ξ (g u)
  have hfc : ContinuousOn f (Icc 0 ε) := by
    intro u hu
    exact ((han (g u) (ball_subset_closedBall (htail u hu))).1.continuousAt.comp
      hgc.continuousAt).continuousWithinAt
  have hfi : InjOn f (Icc 0 ε) := by
    intro u hu v hv huv
    have hguv : g u = g v := hξinj
      (ball_subset_closedBall (htail u hu)) (ball_subset_closedBall (htail v hv)) huv
    have hu01 := hclock_mem u ⟨hu.1, hu.2.trans hε1⟩
    have hv01 := hclock_mem v ⟨hv.1, hv.2.trans hε1⟩
    have hpath : L ⟨clock u, hu01⟩ = L ⟨clock v, hv01⟩ := by
      have h := UpperHalfPlane.coe_injective hguv
      simpa only [g, L.extend_apply hu01, L.extend_apply hv01] using h
    exact hclockinj (congrArg (fun t : unitInterval => (t : ℝ)) (hSeg.1 hpath))
  have hf0 : f 0 = 0 := by
    change ξ (g 0) = 0
    rw [hg0]
    exact hξ0
  have hlocal : ∀ t ∈ Ioo (0 : ℝ) ε, ∃ A B : ℂ,
      ∀ᶠ u in 𝓝 t, f u ∈ line[ℝ, A, B] := by
    intro t ht
    have ht01 : clock t ∈ Ioo (0 : ℝ) 1 := by
      cases first
      · simp only [clock, Bool.false_eq_true, ↓reduceIte]
        constructor <;> linarith [ht.1, ht.2]
      · exact ⟨ht.1, ht.2.trans_le hε1⟩
    let u₀ : unitInterval := ⟨clock t, Ioo_subset_Icc_self ht01⟩
    have hgt : g t = (L u₀ : ℂ) :=
      congrArg (fun z : UpperHalfPlane => (z : ℂ)) (L.extend_apply u₀.property)
    obtain ⟨hreg, e, _hEtar, hEan, hE0, hEcoeff, ta, tb, hat, hbt, hmap, himage⟩ :=
      hSeg.2 u₀ ht01.1 ht01.2
    rw [ordinaryEndpoint_native_chartAt_fun (L.toContinuousMap u₀)]
      at hreg hE0 hmap himage
    change (fun s : unitInterval => e (L s : ℂ)) '' Icc ta tb =
      segment ℝ (e (L ta : ℂ)) (e (L tb : ℂ)) at himage
    have hEs : (L u₀ : ℂ) ∈ e.source := (hmap u₀ ⟨hat.le, hbt.le⟩).2
    have hEt : AnalyticAt ℂ (e : ℂ → ℂ) (g t) := by
      rw [hgt]
      exact hEan _ hEs
    have hEzero : e (g t) = 0 := by
      rw [hgt]
      exact hE0
    have hψne : ψ (g t) ≠ 0 := by
      rw [hgt]
      change upperHalf.indicator ψ (L u₀ : ℂ) ≠ 0 at hreg
      have hzH : (L u₀ : ℂ) ∈ upperHalf := (L u₀).im_pos
      rwa [Set.indicator_of_mem hzH] at hreg
    have hξt : AnalyticAt ℂ ξ (g t) :=
      (han (g t) (ball_subset_closedBall (htail t (Ioo_subset_Icc_self ht)))).1
    have hξsq : ∀ᶠ z in 𝓝 (g t),
        deriv (fun w => ξ w - ξ (g t)) z ^ 2 = ψ z := by
      filter_upwards [isOpen_ball.mem_nhds (htail t (Ioo_subset_Icc_self ht))] with z hz
      have hn := (han z (ball_subset_closedBall hz)).2.2
      norm_num at hn
      simpa only [deriv_sub_const] using hn.symm
    have hEsq : ∀ᶠ z in 𝓝 (g t), deriv (e : ℂ → ℂ) z ^ 2 = ψ z := by
      rw [hgt]
      filter_upwards [e.open_source.mem_nhds hEs,
        isOpen_upperHalf.mem_nhds (L u₀).im_pos] with z hz hzH
      have he := hEcoeff z hz
      change deriv (e : ℂ → ℂ) z ^ 2 = upperHalf.indicator ψ z at he
      rwa [Set.indicator_of_mem hzH] at he
    have hcompare := eq25_3_natural_parameter_unique (hξt.sub analyticAt_const) hEt
      (by change ξ (g t) - ξ (g t) = 0; exact sub_self _) hEzero hξsq hEsq hψne
    obtain ⟨s, hs⟩ : ∃ s : ℂ,
        ∀ᶠ z in 𝓝 (g t), ξ z = s * e z + ξ (g t) := by
      rcases hcompare with h | h
      · refine ⟨1, h.mono ?_⟩
        intro z hz
        simpa only [one_mul] using sub_eq_iff_eq_add.mp hz
      · refine ⟨-1, h.mono ?_⟩
        intro z hz
        simpa only [neg_one_mul] using sub_eq_iff_eq_add.mp hz
    refine ⟨s * e (L ta : ℂ) + ξ (g t), s * e (L tb : ℂ) + ξ (g t), ?_⟩
    have htime : ∀ᶠ u in 𝓝 t, clock u ∈ Ioo (ta : ℝ) (tb : ℝ) :=
      hclock.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hat, hbt⟩)
    filter_upwards [htime, hgc.continuousAt.tendsto.eventually hs] with u hu heq
    have hu01 : clock u ∈ Icc (0 : ℝ) 1 :=
      ⟨ta.property.1.trans hu.1.le, hu.2.le.trans tb.property.2⟩
    let v : unitInterval := ⟨clock u, hu01⟩
    have hv : v ∈ Icc ta tb := ⟨hu.1.le, hu.2.le⟩
    have hImage : e (g u) ∈ segment ℝ (e (L ta : ℂ)) (e (L tb : ℂ)) := by
      have hm : e (L v : ℂ) ∈ (fun w : unitInterval => e (L w : ℂ)) '' Icc ta tb :=
        ⟨v, hv, rfl⟩
      rw [himage] at hm
      have hgu : g u = (L v : ℂ) :=
        congrArg (fun z : UpperHalfPlane => (z : ℂ)) (L.extend_apply hu01)
      rwa [hgu]
    change ξ (g u) ∈ _
    rw [heq]
    exact complex_affine_image_mem_line hImage s (ξ (g t))
  obtain ⟨v, hv, hRay⟩ := complex_arc_ray_of_locally_affineLine hε hfc hfi hf0 hlocal
  exact ⟨ε, hε, hε1, v, hv, hRay⟩

/-- The ordinary endpoint conclusion also applies to the smooth subdivision interface. -/
theorem nativeQuadraticOrdinaryEndpointRay :
    ∀ {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
      (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (_hq : q ≠ 0)
      {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X},
      letI := R.toRiemannAtlas.toChartedSpace
      letI := R.toRiemannAtlas.isManifold
      ∀ _hp : IsUniformization Γ p,
        let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
        let qH := upperHalfNativeQuadratic ψ
          (utm_liftQD_differentiableOn q.property _hp)
        letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
        ∀ {a b : UpperHalfPlane} (L : Path a b),
          HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface L →
          IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
          ∀ first : Bool,
            let z₀ : UpperHalfPlane := if first then a else b
            ψ (z₀ : ℂ) ≠ 0 →
            ∀ ξ : ℂ → ℂ,
              AnalyticAt ℂ ξ (z₀ : ℂ) → ξ (z₀ : ℂ) = 0 →
              deriv ξ (z₀ : ℂ) ≠ 0 →
              (∀ᶠ z in 𝓝 (z₀ : ℂ), deriv ξ z ^ 2 = ψ z) →
              ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ v : ℂ, ‖v‖ = 1 ∧
                ∀ u ∈ Icc (0 : ℝ) ε, ∃ ρ : ℝ, 0 ≤ ρ ∧
                  ξ (L.extend (if first then u else 1 - u) : ℂ) = (ρ : ℂ) * v := by
  intro X _ R q hq Γ p
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b L _hSmooth hSeg
  exact native_quadratic_ordinary_endpoint_ray_of_segment R q hq hp L hSeg

end LowDimensionalTopology.Geometry.Teichmuller
