module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.RankOneLocal
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.StraightRestrictions

/-! # A rank-at-most-one branch containing a nonconstant line segment (`lem:FH-rank-one`) -/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.RankOne

open AnalyticZeroLines ZeroCurvature StraightRestrictions

local notation "Plane" => Fin 2 → ℝ
local notation "P" => ℝ × ℝ
local notation "e₀" => (![(1 : ℝ), 0] : Fin 2 → ℝ)
local notation "e₁" => (![0, (1 : ℝ)] : Fin 2 → ℝ)

private def lineChart : AffineLine → P ≃ₜ P
  | .inl c =>
    { toFun := fun p => (c + p.2, p.1)
      invFun := fun p => (p.2, p.1 - c)
      left_inv := by rintro ⟨s, t⟩; exact Prod.ext rfl (by change c + t - c = t; ring)
      right_inv := by rintro ⟨s, t⟩; exact Prod.ext (by change c + (s - c) = s; ring) rfl
      continuous_toFun := (continuous_const.add continuous_snd).prodMk continuous_fst
      continuous_invFun := continuous_snd.prodMk (continuous_fst.sub continuous_const) }
  | .inr v =>
    { toFun := fun p => (p.1, v.1 * p.1 + v.2 + p.2)
      invFun := fun p => (p.1, p.2 - (v.1 * p.1 + v.2))
      left_inv := by
        rintro ⟨s, t⟩
        exact Prod.ext rfl (by change v.1 * s + v.2 + t - (v.1 * s + v.2) = t; ring)
      right_inv := by
        rintro ⟨s, t⟩
        exact Prod.ext rfl (by change v.1 * s + v.2 + (t - (v.1 * s + v.2)) = t; ring)
      continuous_toFun := continuous_fst.prodMk
        (((continuous_const.mul continuous_fst).add continuous_const).add continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.sub ((continuous_const.mul continuous_fst).add continuous_const)) }

private theorem analyticAt_lineChart (l : AffineLine) (p : P) : AnalyticAt ℝ (lineChart l) p := by
  cases l with
  | inl c => exact (analyticAt_const.add analyticAt_snd).prod analyticAt_fst
  | inr v => exact analyticAt_fst.prod (((analyticAt_const.mul analyticAt_fst).add analyticAt_const).add analyticAt_snd)

private theorem lineChart_axis (l : AffineLine) (t : ℝ) : lineChart l (t, 0) = linePoint l t := by
  cases l <;> simp [lineChart, linePoint]

private def residual (M : AffineLine) (p : Plane) : ℝ :=
  match M with
  | .inl c => p 0 - c
  | .inr v => p 1 - (v.1 * p 0 + v.2)

private theorem mem_line_iff_residual (M : AffineLine) (p : Plane) :
    coords p ∈ range (linePoint M) ↔ residual M p = 0 := by
  cases M with
  | inl c =>
    constructor
    · rintro ⟨t, ht⟩
      exact sub_eq_zero.mpr (congrArg Prod.fst ht).symm
    · intro h
      exact ⟨p 1, Prod.ext (sub_eq_zero.mp h).symm rfl⟩
  | inr v =>
    constructor
    · rintro ⟨t, ht⟩
      have hx : t = p 0 := congrArg Prod.fst ht
      have hy : v.1 * t + v.2 = p 1 := congrArg Prod.snd ht
      rw [hx] at hy
      exact sub_eq_zero.mpr hy.symm
    · intro h
      exact ⟨p 0, Prod.ext rfl (sub_eq_zero.mp h).symm⟩

private theorem analyticAt_residual (M : AffineLine) (p : Plane) : AnalyticAt ℝ (residual M) p := by
  have hc (i : Fin 2) : AnalyticAt ℝ (fun z : Plane => z i) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).analyticAt p
  cases M with
  | inl c => exact (hc 0).sub analyticAt_const
  | inr v => exact (hc 1).sub ((analyticAt_const.mul (hc 0)).add analyticAt_const)

private theorem det_apply (L : Plane →L[ℝ] Plane) (u v : Plane) :
    det₂ (L u) (L v) = det₂ (L e₀) (L e₁) * det₂ u v := by
  have expand (x : Plane) : L x = x 0 • L e₀ + x 1 • L e₁ := by
    have he : x = x 0 • e₀ + x 1 • e₁ := by
      funext i
      fin_cases i
      · change x 0 = x 0 * 1 + x 1 * 0
        ring
      · change x 1 = x 0 * 0 + x 1 * 1
        ring
    calc
      L x = L (x 0 • e₀ + x 1 • e₁) := congrArg L he
      _ = _ := by rw [L.map_add, L.map_smul, L.map_smul]
  rw [expand u, expand v]
  simp only [det₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem image_subset_line_of_rank_le_one {R : Plane → Plane} {V : Set Plane}
    (hV : IsOpen V) (hc : IsPreconnected V) (hR : AnalyticOnNhd ℝ R V)
    (hrank : ∀ x ∈ V, jacobian R x = 0) {I : Set ℝ} (hI : IsOpen I) (hcI : IsPreconnected I)
    (L M : AffineLine)
    (hseg : ∀ t ∈ I, coords.symm (linePoint L t) ∈ V ∧
      coords (R (coords.symm (linePoint L t))) ∈ range (linePoint M))
    (hnc : ∃ u ∈ I, ∃ v ∈ I, R (coords.symm (linePoint L u)) ≠ R (coords.symm (linePoint L v))) :
    ∀ x ∈ V, coords (R x) ∈ range (linePoint M) := by
  classical
  let S := (lineChart L).trans coords.symm.toHomeomorph
  let W := S ⁻¹' V
  let f (z : P) := R (S z)
  have hs (z : P) : AnalyticAt ℝ S z :=
    (coords.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_lineChart L _)
  have hSaxis (t : ℝ) : S (t, 0) = coords.symm (linePoint L t) :=
    congrArg coords.symm (lineChart_axis L t)
  have hw : IsOpen W := hV.preimage S.continuous
  have hwc : IsPreconnected W := S.isPreconnected_preimage.mpr hc
  have hf : AnalyticOnNhd ℝ f W := fun z hz => (hR (S z) hz).comp (hs z)
  have haxis (t : ℝ) (ht : t ∈ I) : (t, (0 : ℝ)) ∈ W ∧ coords (f (t, 0)) ∈ range (linePoint M) := by
    change S (t, 0) ∈ V ∧ coords (R (S (t, 0))) ∈ range (linePoint M)
    rw [hSaxis]
    exact hseg t ht
  obtain ⟨s, hsI, t, htI, hne⟩ := hnc
  have hne' : f (s, 0) ≠ f (t, 0) := by simpa only [f, hSaxis] using hne
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, f (s, 0) i ≠ f (t, 0) i := by
    by_contra hall
    apply hne'
    funext j
    by_contra hj
    exact hall ⟨j, hj⟩
  let U (z : P) := f z i
  let u (r : ℝ) := U (r, 0)
  have hU : AnalyticOnNhd ℝ U W := fun z hz =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).analyticAt _).comp (hf z hz)
  have hu : AnalyticOnNhd ℝ u I := fun z hz =>
    (hU (z, 0) (haxis z hz).1).comp (f := fun r : ℝ => (r, (0 : ℝ)))
      (analyticAt_id.prod analyticAt_const)
  obtain ⟨q, hq, hqreg⟩ : ∃ q ∈ I, deriv u q ≠ 0 := by
    by_contra hall
    apply hi
    refine hI.is_const_of_deriv_eq_zero hcI hu.differentiableOn ?_ hsI htI
    intro z hz
    change deriv u z = 0
    by_contra h
    exact hall ⟨z, hz, h⟩
  have hp : (q, (0 : ℝ)) ∈ W := (haxis q hq).1
  have hd : HasDerivAt u (fderiv ℝ U (q, 0) (1, 0)) q :=
    (hU _ hp).differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (0 : ℝ))) q
      ((hasDerivAt_id q).prodMk (hasDerivAt_const q (0 : ℝ)))
  have hr : ∀ᶠ z in 𝓝 (q, (0 : ℝ)), ∀ v w : P, det₂ (fderiv ℝ f z v) (fderiv ℝ f z w) = 0 := by
    filter_upwards [hw.mem_nhds hp] with z hz
    intro v w
    have h := (hR (S z) hz).differentiableAt.hasFDerivAt.comp z (hs z).differentiableAt.hasFDerivAt
    change det₂ (fderiv ℝ (R ∘ S) z v) (fderiv ℝ (R ∘ S) z w) = 0
    rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, det_apply,
      show det₂ (fderiv ℝ R (S z) e₀) (fderiv ℝ R (S z) e₁) = 0 from hrank _ hz, zero_mul]
  have hline : ∀ᶠ z in 𝓝 (q, (0 : ℝ)), coords (f z) ∈ range (linePoint M) := by
    apply local_image_of_axis (T := {y : Plane | coords y ∈ range (linePoint M)}) i (hf _ hp)
      (fun h => hqreg (hd.deriv.trans h)) hr
    filter_upwards [hI.mem_nhds hq] with z hz
    exact (haxis z hz).2
  have han : AnalyticOnNhd ℝ (fun z => residual M (f z)) W :=
    fun z hz => (analyticAt_residual M _).comp (hf z hz)
  have hzero : (fun z => residual M (f z)) =ᶠ[𝓝 (q, (0 : ℝ))] 0 :=
    hline.mono fun z hz => (mem_line_iff_residual M (f z)).mp hz
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hwc hp hzero
  intro x hx
  have hx' : S.symm x ∈ W := by
    change S (S.symm x) ∈ V
    rwa [S.apply_symm_apply]
  apply (mem_line_iff_residual M (R x)).mpr
  have h := hall hx'
  change residual M (R (S (S.symm x))) = 0 at h
  rwa [S.apply_symm_apply] at h

end LowDimensionalTopology.Geometry.GeodesicRigidity.RankOne
