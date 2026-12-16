module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticPolygonCornerSector
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticModelStrictSector
public import Mathlib.Analysis.Meromorphic.Order

/-!
# The local angle bound for the original quadratic geodesic

The native clock supplies nearby non-vertex points on both actual sides.
If the corner is too small, the developed sector competitor is shorter
than the two radial pieces. The same native quadratic distance bounds the
two pieces from below and the competitor from above.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped Real Topology ENNReal NNReal Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem angle_native_chartAt_fun (x : UpperHalfPlane) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    (chartAt ℂ x : UpperHalfPlane → ℂ) = UpperHalfPlane.coe := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  have hx := chart_mem_atlas ℂ x
  change chartAt ℂ x ∈ ({UpperHalfPlane.ofComplex.symm} :
    Set (OpenPartialHomeomorph UpperHalfPlane ℂ)) at hx
  rw [Set.mem_singleton_iff.mp hx]
  rfl

private theorem meromorphicOrderAt_normalized_quadratic
    {ψ ξ : ℂ → ℂ} {z₀ : ℂ} (m : ℕ)
    (hξ : AnalyticAt ℂ ξ z₀) (hξ0 : ξ z₀ = 0) (hξd : deriv ξ z₀ ≠ 0)
    (hnormal : ∀ᶠ z in 𝓝 z₀,
      ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) :
    meromorphicOrderAt ψ z₀ = (m : ℤ) := by
  have hc : ((m : ℂ) + 2) / 2 ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    exact_mod_cast (show (m : ℝ) + 2 ≠ 0 by positivity)
  have he : ψ =ᶠ[𝓝[≠] z₀]
      (fun z => ((((m : ℂ) + 2) / 2) ^ 2 * deriv ξ z ^ 2) * ξ z ^ m) := by
    filter_upwards [hnormal.filter_mono nhdsWithin_le_nhds] with z hz
    rw [hz]
    ring
  have hpow : meromorphicOrderAt (fun z => ξ z ^ m) z₀ = (m : ℤ) := by
    have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero
      (f := fun w : ℂ => w ^ m) hξ hξd
    rw [hξ0] at hcomp
    have hz : meromorphicOrderAt (fun w : ℂ => w ^ m) 0 = (m : ℤ) := by
      have hfun : ((fun w : ℂ => w - 0) ^ m) = (fun w : ℂ => w ^ m) := by
        funext w
        simp only [Pi.pow_apply, sub_zero]
      have ho := meromorphicOrderAt_pow_id_sub_const (x := (0 : ℂ)) (n := m)
      rw [hfun] at ho
      simpa only [WithTop.coe_natCast] using ho
    exact hcomp.trans hz
  calc meromorphicOrderAt ψ z₀ = meromorphicOrderAt
        (fun z => ((((m : ℂ) + 2) / 2) ^ 2 * deriv ξ z ^ 2) * ξ z ^ m) z₀ :=
      meromorphicOrderAt_congr he
    _ = meromorphicOrderAt (fun z => ξ z ^ m) z₀ :=
      meromorphicOrderAt_mul_of_ne_zero
        (analyticAt_const.mul (hξ.deriv.pow 2))
        (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hξd))
    _ = (m : ℤ) := hpow

/-- The original affine coefficient, zero order, polygon corner and
non-pausing native path satisfy the local angle bound. -/
theorem quadraticGeodesicLocalAngleBound
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    (by
      exact letI := R.toRiemannAtlas.toChartedSpace
          letI := R.toRiemannAtlas.isManifold
          ∀ hp : IsUniformization Γ p,
            let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
            let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
            letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
            ∀ {a b : UpperHalfPlane} (δ : Path a b),
              IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) δ →
              ∀ (c : ℂ) (r : ℝ), 0 < r →
                MapsTo (fun w : ℂ => c + (r : ℂ) * w) unitDisc upperHalf →
                ∀ (n : ℕ) [NeZero n]
                  (P : PhiPolygon (fun w => (r : ℂ) ^ 2 * ψ (c + (r : ℂ) * w)) n)
                  (j : Fin n) (l v : ℝ),
                  FollowsActualPolygonCorner δ l v c r P j →
                  ∀ m : ℕ,
                    meromorphicOrderAt (fun w => (r : ℂ) ^ 2 * ψ (c + (r : ℂ) * w))
                      (P.vert j) = (m : ℤ) →
                    2 * π / ((m : ℝ) + 2) ≤ P.angle j) := by
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.t2Space
  let := upperHalfNativeSurface.connectedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b δ hδ c r hr hmap n hn P j l v hcorner m hm
  by_contra! hangle
  have hvertex : P.vert j ∈ unitDisc := by
    apply P.closure_sub
    apply frontier_subset_closure
    rw [P.frontier_eq]
    exact mem_iUnion.mpr ⟨j, ⟨0, ⟨le_rfl, zero_le_one⟩, P.side_start j⟩⟩
  let z₀ : UpperHalfPlane := ⟨c + (r : ℂ) * P.vert j, hmap hvertex⟩
  have hqne : (q : X → ℂ → ℂ) ≠ 0 := fun he => hq (Subtype.ext he)
  have hHne : (qH : UpperHalfPlane → ℂ → ℂ) ≠ 0 := by
    obtain ⟨z, hz, hψz⟩ := utm_liftQD_ne q.property hqne hp
    intro he
    have hez := congrFun (congrFun he ⟨z, hz⟩) z
    change upperHalf.indicator ψ z = 0 at hez
    rw [Set.indicator_of_mem hz] at hez
    exact hψz hez
  obtain ⟨k, ξ, hξ, hξ0, hξd, hnormal⟩ := s25e_natural_chart qH.property hHne z₀
  have hchart := angle_native_chartAt_fun z₀
  have hξ' : AnalyticAt ℂ ξ (z₀ : ℂ) := by simpa only [hchart] using hξ
  have hξ0' : ξ (z₀ : ℂ) = 0 := by simpa only [hchart] using hξ0
  have hξd' : deriv ξ (z₀ : ℂ) ≠ 0 := by simpa only [hchart] using hξd
  have hnormalψ : ∀ᶠ z in 𝓝 (z₀ : ℂ),
      ψ z = (((k : ℂ) + 2) / 2) ^ 2 * ξ z ^ k * deriv ξ z ^ 2 := by
    have hn' := hnormal
    rw [hchart] at hn'
    filter_upwards [hn', isOpen_upperHalf.mem_nhds z₀.im_pos] with z hz hzH
    change upperHalf.indicator ψ z = _ at hz
    rwa [Set.indicator_of_mem hzH] at hz
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hA : HasDerivAt (fun w : ℂ => c + (r : ℂ) * w) (r : ℂ) (P.vert j) := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (P.vert j)).const_mul (r : ℂ)).const_add c)
  have horder : meromorphicOrderAt ψ (z₀ : ℂ) = (m : ℤ) := by
    have hscale : meromorphicOrderAt
        (fun w => (r : ℂ) ^ 2 * ψ (c + (r : ℂ) * w)) (P.vert j) =
        meromorphicOrderAt (fun w => ψ (c + (r : ℂ) * w)) (P.vert j) :=
      meromorphicOrderAt_mul_of_ne_zero analyticAt_const (pow_ne_zero 2 hrne)
    have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero
      (f := ψ) (g := fun w : ℂ => c + (r : ℂ) * w) (x := P.vert j)
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
      (by rw [hA.deriv]; exact hrne)
    exact hcomp.symm.trans (hscale.symm.trans hm)
  have hkm : k = m := by
    have he := (meromorphicOrderAt_normalized_quadratic k hξ' hξ0' hξd' hnormalψ).symm.trans horder
    exact_mod_cast (WithTop.coe_injective he)
  subst k
  let θ : ℝ := Real.pi / (((m : ℝ) + 2) / 2)
  have hθeq : θ = 2 * Real.pi / ((m : ℝ) + 2) := by
    dsimp only [θ]
    rw [div_div_eq_mul_div, mul_comm]
  have hθ : θ ≤ Real.pi := by
    dsimp only [θ]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Real.pi_pos]
  obtain ⟨u, hu, huz, hpoints⟩ := followsActualPolygonCorner_sector_points δ hδ.2 hr P j
    hcorner hξ'.hasStrictDerivAt.hasDerivAt hξ0' hξd' hθ (by rwa [hθeq])
  have huz₀ : δ.extend u = z₀ := UpperHalfPlane.coe_injective huz
  obtain ⟨W, hW, hlower⟩ := s25e_surface_lower qH.property hHne z₀ m ξ hξ hξ0 hξd hnormal
  obtain ⟨V, hV, hVW, hupper⟩ :=
    s25e_surface_upper qH.property hHne z₀ m ξ hξ hξ0 hξd hnormal W hW
  have hnear : ∀ᶠ t in 𝓝 u, δ.extend t ∈ V :=
    δ.continuous_extend.continuousAt.eventually (by rw [huz₀]; exact hV)
  obtain ⟨τ, hτ, hτV⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨ε, hε, hshort⟩ := hδ.1 u (Ioo_subset_Icc_self hu)
  obtain ⟨s, t, hs, ht, horderst, hsρ, htρ, hξs, hξt, hsector⟩ :=
    hpoints (min ε τ) (lt_min hε hτ)
  have hnearby (w : ℝ) (hw : w ∈ Ioo (u - min ε τ) (u + min ε τ)) :
      u - ε < w ∧ w < u + ε ∧ δ.extend w ∈ V := by
    refine ⟨?_, ?_, hτV ?_⟩
    · linarith [min_le_left ε τ, hw.1]
    · linarith [min_le_left ε τ, hw.2]
    · rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [min_le_right ε τ, hw.1],
        by linarith [min_le_right ε τ, hw.2]⟩
  have huV : δ.extend u ∈ V := by rw [huz₀]; exact mem_of_mem_nhds hV
  have hcoordinate0 : ξ (δ.extend u : ℂ) = 0 := by rw [huz₀]; exact hξ0'
  have hc : 0 < ((m : ℝ) + 2) / 2 := by positivity
  have hcontr (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
      (hxu : x < u) (huy : u < y)
      (hxnear : u - ε < x ∧ x < u + ε ∧ δ.extend x ∈ V)
      (hynear : u - ε < y ∧ y < u + ε ∧ δ.extend y ∈ V)
      (hξx : ξ (δ.extend x : ℂ) ≠ 0) (hξy : ξ (δ.extend y : ℂ) ≠ 0)
      (hsec : Real.cos θ * ‖ξ (δ.extend y : ℂ) / ξ (δ.extend x : ℂ)‖ <
        (ξ (δ.extend y : ℂ) / ξ (δ.extend x : ℂ)).re) : False := by
    have hdistlower (x' y' : UpperHalfPlane) (hx' : x' ∈ V) (hy' : y' ∈ V) :
        metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
          (ξ (x' : ℂ)) (ξ (y' : ℂ)) ≤ phiDistRS (qH : UpperHalfPlane → ℂ → ℂ) x' y' := by
      apply le_iInf
      intro γ
      simpa only [hchart] using hlower x' (hVW hx') y' (hVW hy') γ
    have hleft : ENNReal.ofReal (‖ξ (δ.extend x : ℂ)‖ ^ (((m : ℝ) + 2) / 2)) ≤
        phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) δ x u := by
      rw [hshort x hx u (Ioo_subset_Icc_self hu) hxnear.1 hxu (lt_add_of_pos_right u hε)]
      have hl := (quadraticModel_radial_increment_le_dist m
        (ξ (δ.extend x : ℂ)) (ξ (δ.extend u : ℂ))).trans
          (hdistlower _ _ hxnear.2.2 huV)
      simpa only [hcoordinate0, norm_zero, Real.zero_rpow hc.ne', zero_sub,
        abs_neg, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hl
    have hright : ENNReal.ofReal (‖ξ (δ.extend y : ℂ)‖ ^ (((m : ℝ) + 2) / 2)) ≤
        phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) δ u y := by
      rw [hshort u (Ioo_subset_Icc_self hu) y hy (sub_lt_self u hε) huy hynear.2.1]
      have hl := (quadraticModel_radial_increment_le_dist m
        (ξ (δ.extend u : ℂ)) (ξ (δ.extend y : ℂ))).trans
          (hdistlower _ _ huV hynear.2.2)
      simpa only [hcoordinate0, norm_zero, Real.zero_rpow hc.ne', sub_zero,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hl
    have hlow : ENNReal.ofReal (‖ξ (δ.extend x : ℂ)‖ ^ (((m : ℝ) + 2) / 2) +
        ‖ξ (δ.extend y : ℂ)‖ ^ (((m : ℝ) + 2) / 2)) ≤
        phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) δ x y := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (add_le_add hleft hright).trans (s25i_split_ge δ hxu.le huy.le)
    have hupp : phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) δ x y <
        ENNReal.ofReal (‖ξ (δ.extend x : ℂ)‖ ^ (((m : ℝ) + 2) / 2) +
          ‖ξ (δ.extend y : ℂ)‖ ^ (((m : ℝ) + 2) / 2)) := by
      rw [hshort x hx y hy hxnear.1 (hxu.trans huy) hynear.2.1]
      obtain ⟨γ, _, hγ⟩ := hupper (δ.extend x) hxnear.2.2 (δ.extend y) hynear.2.2
      have hd : phiDistRS (qH : UpperHalfPlane → ℂ → ℂ) (δ.extend x) (δ.extend y) ≤
          metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
            (ξ (δ.extend x : ℂ)) (ξ (δ.extend y : ℂ)) := by
        apply iInf_le_of_le γ
        simpa only [hchart] using hγ
      exact hd.trans_lt (quadraticModel_dist_lt_radial_sum m hξx hξy hsec)
    exact not_lt_of_ge hlow hupp
  rcases horderst with ⟨hsu, hut⟩ | ⟨htu, hus⟩
  · exact hcontr s t hs ht hsu hut (hnearby s hsρ) (hnearby t htρ) hξs hξt
      (complex_strict_sector_div_swap hξt hξs hsector)
  · exact hcontr t s ht hs htu hus (hnearby t htρ) (hnearby s hsρ) hξt hξs hsector

end LowDimensionalTopology.Geometry.Teichmuller
