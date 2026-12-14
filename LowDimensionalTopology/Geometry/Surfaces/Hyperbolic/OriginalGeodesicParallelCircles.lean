module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleClosedGeodesic
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedLengthSpectrum
public import LowDimensionalTopology.Geometry.Fuchsian.Collar.CanonicalCylinderCoordinates
public import LowDimensionalTopology.Geometry.Fuchsian.Displacement.EllipticFree.EllipticFreeDisplacementBounds
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent

/-!
# Parallel circles in the actual original geodesic collar

The proved canonical metric collar has exactly the integer fibers of the
original full-period covering matrix. Two constant transverse coordinates in
that collar give disjoint embedded circles. Their covering witnesses use the
same original matrix, so both retain the geodesic's full oriented free class.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Mobius
  LowDimensionalTopology.Geometry.Fuchsian
  LowDimensionalTopology.Geometry.Teichmuller

private theorem parallelCircle_logRatio_smul (s u k : ℝ) :
    hLogDilationSL s • halfPlaneLogRatioHomeomorph.symm (u, k) =
      halfPlaneLogRatioHomeomorph.symm (u + 2 * s, k) := by
  apply UpperHalfPlane.ext
  rw [hLogDilationSL_coe]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      halfPlaneLogRatioHomeomorph_symm_re, halfPlaneLogRatioHomeomorph_symm_im,
      Real.exp_add] <;> ring

/-- The original metric collar of a single-traversal geodesic supplies two
actual disjoint embedded circles in that same full oriented free class. -/
theorem OriginalClosedGeodesic.exists_disjoint_essentialSimpleCircles
    {X : Type} [TopologicalSpace X] [CompactSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ c d : EssentialSimpleCircle X,
      LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop ∧
      LiZhongQC.FreelyHomotopic (circleRepresentativeLoop d.val) q.toLoop ∧
      Disjoint (range c.val) (range d.val) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, _hA, _htA, hAΓ, hAcov, hsimple, hfib⟩ :=
    q.exists_canonical_collar_fibers_of_circle_injective hp hq
  obtain ⟨Q, s, hs, hQA⟩ :=
    realSLMobius_hyperbolic_positive_log_normal_form A hsimple.2.1
  let B := Q * A * Q⁻¹
  let point (u k : ℝ) := halfPlaneLogRatioHomeomorph.symm (u, k)
  have hBpow (n : ℤ) : B ^ n = Q * A ^ n * Q⁻¹ := by
    simpa only [B, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
      (((MulAut.conj Q).toMonoidHom).map_zpow A n).symm
  have hBaction (n : ℤ) (z : ℍ) :
      B ^ n • z = hLogDilationSL ((n : ℝ) * s) • z := by
    have he : realSLMobius (B ^ n) = realSLMobius (hLogDilationSL ((n : ℝ) * s)) := by
      rw [map_zpow, hQA, ← map_zpow, hLogDilationSL_zpow]
    exact congrArg (fun f : ℍ ≃ᵢ ℍ => f z)
      (hSLIsometry_eq_of_realSLMobius_eq _ _ he)
  have hBpoint (n : ℤ) (u k : ℝ) :
      B ^ n • point u k = point (u + 2 * ((n : ℝ) * s)) k := by
    rw [hBaction]
    exact parallelCircle_logRatio_smul _ _ _
  have hcan (u k : ℝ) (hk : |Real.sinh s * k| < 1) :
      Q⁻¹ • point u k ∈ hCanonicalRegion A := by
    have hD : point u k ∈ hCanonicalRegion (hLogDilationSL s) := by
      rw [hCanonicalRegion_logDilation]
      change |Real.sinh s * (Real.exp u * k)| < Real.exp u
      rw [show Real.sinh s * (Real.exp u * k) = Real.exp u * (Real.sinh s * k) by ring,
        abs_mul, abs_of_pos (Real.exp_pos u)]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hk (Real.exp_pos u)
    rw [← hCanonicalRegion_congr _ _ hQA] at hD
    apply (hCanonicalRegion_conjugation_mem A Q (Q⁻¹ • point u k)).mp
    simpa only [smul_inv_smul] using hD
  have hfiber (u k v m : ℝ) (hk : |Real.sinh s * k| < 1)
      (hm : |Real.sinh s * m| < 1)
      (he : M.halfPlaneCover (Q⁻¹ • point u k) =
        M.halfPlaneCover (Q⁻¹ • point v m)) :
      ∃ n : ℤ, v = u + 2 * ((n : ℝ) * s) ∧ m = k := by
    obtain ⟨n, hn⟩ :=
      (hfib _ (hcan u k hk) _ (hcan v m hm)).mp he
    have hpoint : point v m = B ^ n • point u k := by
      calc
        point v m = Q • (Q⁻¹ • point v m) := (smul_inv_smul Q _).symm
        _ = Q • (A ^ n • (Q⁻¹ • point u k)) := by rw [hn]
        _ = B ^ n • point u k := by rw [hBpow, mul_smul, mul_smul]
    rw [hBpoint] at hpoint
    have hcoord : (v, m) = (u + 2 * ((n : ℝ) * s), k) :=
      halfPlaneLogRatioHomeomorph.symm.injective hpoint
    exact ⟨n, congrArg Prod.fst hcoord, congrArg Prod.snd hcoord⟩
  let γ (k t : ℝ) : ℍ := Q⁻¹ • point (2 * s * t) k
  have hγc (k : ℝ) : Continuous (γ k) :=
    (continuous_const_smul Q⁻¹).comp
      (halfPlaneLogRatioHomeomorph.symm.continuous.comp
        ((continuous_const.mul continuous_id).prodMk continuous_const))
  have hγshift (k t : ℝ) (n : ℤ) : γ k (t + n) = A ^ n • γ k t := by
    change Q⁻¹ • point (2 * s * (t + n)) k = A ^ n • (Q⁻¹ • point (2 * s * t) k)
    rw [show 2 * s * (t + n) = 2 * s * t + 2 * ((n : ℝ) * s) by ring,
      ← hBpoint, hBpow, mul_smul, mul_smul, inv_smul_smul]
  let β (k t : ℝ) := M.halfPlaneCover (γ k t)
  have hβc (k : ℝ) : Continuous (β k) := hp.1.continuous.comp (hγc k)
  have hβper (k : ℝ) : Function.Periodic (β k) 1 := by
    intro t
    change M.halfPlaneCover (γ k (t + 1)) = M.halfPlaneCover (γ k t)
    rw [show γ k (t + 1) = A • γ k t by
      simpa only [Int.cast_one, zpow_one] using hγshift k t 1]
    exact LiZhongQC.s30a_p_smul hp hAΓ _
  have hβinj (k : ℝ) (hk : |Real.sinh s * k| < 1) :
      Function.Injective ((hβper k).lift : AddCircle (1 : ℝ) → X) := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with
    | H u =>
      induction y using QuotientAddGroup.induction_on with
      | H v =>
        change β k u = β k v at hxy
        obtain ⟨n, hn, _⟩ := hfiber (2 * s * u) k (2 * s * v) k hk hk hxy
        have hv : v = u + n := by
          apply mul_left_cancel₀ (show 2 * s ≠ 0 by positivity)
          calc
            2 * s * v = 2 * s * u + 2 * ((n : ℝ) * s) := hn
            _ = 2 * s * (u + n) := by ring
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        apply AddSubgroup.mem_zmultiples_iff.mpr
        refine ⟨-n, ?_⟩
        simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
        linarith only [hv]
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hβliftc (k : ℝ) : Continuous ((hβper k).lift : AddCircle (1 : ℝ) → X) :=
    continuous_coinduced_dom.2 (hβc k)
  let c (k : ℝ) : C(Circle, X) :=
    ⟨fun z => (hβper k).lift (e.symm z),
      (hβliftc k).comp e.symm.continuous⟩
  have hexp (t : ℝ) : e (t : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * t) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    simp only [div_one]
  have happ (k t : ℝ) : c k (Circle.exp (2 * Real.pi * t)) = β k t := by
    change (hβper k).lift (e.symm (Circle.exp (2 * Real.pi * t))) = β k t
    rw [← hexp, e.symm_apply_apply]
    exact (hβper k).lift_coe t
  have hcrange (k : ℝ) : range (c k) = range (β k) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      have hmem (w : AddCircle (1 : ℝ)) : (hβper k).lift w ∈ range (β k) := by
        induction w using QuotientAddGroup.induction_on with
        | H t => exact ⟨t, rfl⟩
      exact hmem (e.symm z)
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp (2 * Real.pi * t), happ k t⟩
  have hccov (k : ℝ) : LiZhongQC.Covers M.halfPlaneCover A (circleRepresentativeLoop (c k)) := by
    refine ⟨γ k, (hγc k).continuousOn, ?_, ?_⟩
    · intro t ht
      rw [Path.extend_apply _ ht]
      exact ((congrFun (Path.map_coe Circle.expLoop (c k).continuous) ⟨t, ht⟩).trans
        ((congrArg (c k) (Circle.expLoop_apply ⟨t, ht⟩)).trans (happ k t))).symm
    · simpa only [Int.cast_one, zero_add, zpow_one] using hγshift k 0 1
  have hcq (k : ℝ) : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop (c k)) q.toLoop :=
    LiZhongQC.s30a_fh_of_conj hp hAΓ Γ.one_mem (κ := 1)
      (fun _ => by simp) (hccov k) hAcov
  have hcessential (k : ℝ) (hk : |Real.sinh s * k| < 1) :
      Function.Injective (c k) ∧ ¬ (c k).Nullhomotopic := by
    refine ⟨(hβinj k hk).comp e.symm.injective, ?_⟩
    intro hnull
    obtain ⟨x, hx⟩ := circleRepresentativeLoop_null_of_null hnull
    exact q.not_isNullHomotopicLoop
      ⟨x, LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_symm (hcq k)) hx⟩
  have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  let k := 1 / (2 * Real.sinh s)
  have hkpos : 0 < k := by positivity
  have hk : |Real.sinh s * k| < 1 := by
    have he : Real.sinh s * k = 1 / 2 := by
      dsimp only [k]
      field_simp [hsinh.ne']
    rw [he]
    norm_num
  have hzero : |Real.sinh s * 0| < 1 := by simp
  refine ⟨⟨c 0, hcessential 0 hzero⟩, ⟨c k, hcessential k hk⟩, hcq 0, hcq k, ?_⟩
  change Disjoint (range (c 0)) (range (c k))
  rw [hcrange, hcrange]
  apply Set.disjoint_left.mpr
  rintro x ⟨u, rfl⟩ ⟨v, hv⟩
  obtain ⟨_n, _hn, hkzero⟩ := hfiber (2 * s * u) 0 (2 * s * v) k hzero hk hv.symm
  exact hkpos.ne' hkzero

end LowDimensionalTopology.Geometry.Surfaces
