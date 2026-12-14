module

public import LowDimensionalTopology.Geometry.Teichmuller.SmoothQCSharpBeltramiBound
public import LowDimensionalTopology.Geometry.Teichmuller.SourceMarkingSurjectivity
public import LowDimensionalTopology.Geometry.Teichmuller.SourceReferenceChange

/-!
# Correct the smooth realization into the fixed original target

Equality of the actual marked classes supplies a biholomorphism between their
possibly different targets. Composing the first smooth marking with this
biholomorphism and the inverse second marking gives a smooth map into the
fixed original target. The original marking homotopy supplies its free
homotopy class. The exact source QC constants give the coefficient bound.

The marked equivalence and QC composition interfaces reuse Wu Xiaobin's
Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces LiZhongQC

private theorem coefficient_bound_of_product
    {k r : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (((1 + k) / (1 - k) * ((1 + r) / (1 - r))) - 1) /
      (((1 + k) / (1 - k) * ((1 + r) / (1 - r))) + 1) ≤ k + r := by
  let K := (1 + k) / (1 - k) * ((1 + r) / (1 - r))
  have hk : 0 < 1 - k := sub_pos.mpr hk1
  have hr : 0 < 1 - r := sub_pos.mpr hr1
  have hKr : 0 < 1 + k * r := by linarith [mul_nonneg hk0 hr0]
  have hK : 0 < K :=
    mul_pos (div_pos (by linarith) hk) (div_pos (by linarith) hr)
  have hformula : (K - 1) / (K + 1) = (k + r) / (1 + k * r) := by
    apply (div_eq_div_iff (by linarith : K + 1 ≠ 0) hKr.ne').mpr
    dsimp only [K]
    field_simp [hk.ne', hr.ne']
    ring
  change (K - 1) / (K + 1) ≤ k + r
  rw [hformula]
  apply (div_le_iff₀ hKr).mpr
  nlinarith [mul_nonneg (add_nonneg hk0 hr0) (mul_nonneg hk0 hr0)]

universe u

/-- Two actual smooth realizations whose original marked classes match give
a smooth map between the fixed original surfaces in the specified homotopy
class, with the sharp composition estimate bounded by the sum of coefficients. -/
theorem exists_smooth_fixedTarget_correction
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y) (e : X ≃ₜ Y)
    (he : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace; IsQCRS e) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := S.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    letI := S.toRiemannAtlas.isManifold
    ∀ (m : MarkedRS X) (a : MarkedRS Y)
      (M : SmoothSurfaceEquiv R.toRiemannSurface m.X.toNative.toRiemannSurface)
      (A : SmoothSurfaceEquiv S.toRiemannSurface a.X.toNative.toRiemannSurface),
      M.toHomeomorph = m.marking → A.toHomeomorph = a.marking →
      PreservesComplexOrientation R.toRiemannAtlas m.X.toNative.toRiemannAtlas
        M.toHomeomorph →
      PreservesComplexOrientation S.toRiemannAtlas a.X.toNative.toRiemannAtlas
        A.toHomeomorph →
      ∀ {k r : ℝ}, 0 ≤ k → k < 1 → 0 ≤ r → r < 1 →
      IsKQCRS m.marking ((1 + k) / (1 - k)) →
      IsKQCRS a.marking ((1 + r) / (1 - r)) →
      SourceReferenceChange.quotientMap e he (Quot.mk _ m) = Quot.mk _ a →
      letI := R.compactSpace
      ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
        (hF : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph),
        ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
          (ContinuousMap.ofClass e) ∧ (F.beltrami hF).supNorm ≤ k + r := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.isManifold
  let := R.compactSpace
  intro m a M A hM hA hMpos hApos k r hk0 hk1 hr0 hr1 hm ha hclass
  have hclasses : (Quot.mk _ (SourceReferenceChange.marked e he m) : TeichSpace Y) =
      Quot.mk _ a := hclass
  obtain ⟨c, hc, hhom⟩ := s29_m_equiv_of_eq hclasses
  have hcan : RiemannAnalyticMap m.X.toNative.toRiemannAtlas
      a.X.toNative.toRiemannAtlas c :=
    (analyticHomeomorph_ofManifold_iff_sourceBiholomorphic
      (CX := m.X.chartedSpace) (CY := a.X.chartedSpace)
      (MX := m.X.isManifold) (MY := a.X.isManifold) c).mpr hc
  let C : SmoothSurfaceEquiv m.X.toNative.toRiemannSurface a.X.toNative.toRiemannSurface :=
    SmoothSurfaceEquiv.ofConformalHomeomorph _ _ c hcan
  have hCpos : PreservesComplexOrientation m.X.toNative.toRiemannAtlas
      a.X.toNative.toRiemannAtlas C.toHomeomorph :=
    SmoothSurfaceEquiv.ofConformalHomeomorph_preservesComplexOrientation _ _ c hcan
  let F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface :=
    SmoothSurfaceEquiv.trans (SmoothSurfaceEquiv.trans M C) (SmoothSurfaceEquiv.symm A)
  have hChome : C.toHomeomorph = c :=
    SmoothSurfaceEquiv.ofConformalHomeomorph_toHomeomorph
      m.X.toNative.toRiemannSurface a.X.toNative.toRiemannSurface c hcan
  have hFhome : F.toHomeomorph = (m.marking.trans c).trans a.marking.symm := by
    simp only [F, SmoothSurfaceEquiv.trans_toHomeomorph,
      SmoothSurfaceEquiv.symm_toHomeomorph, hChome, hM, hA]
  have hFpos : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas
      F.toHomeomorph :=
    (PreservesComplexOrientation.homeomorph_symm A.toHomeomorph hApos).comp
      (hCpos.comp hMpos M.toHomeomorph.continuous)
      (M.toHomeomorph.trans C.toHomeomorph).continuous
  have hmc : IsKQCRS (m.marking.trans c) ((1 + k) / (1 - k)) := by
    simpa only [mul_one] using (eq23_4 hm ((isKQCRS_one_iff c).mpr hc)).1
  have hFqc : IsKQCRS F.toHomeomorph
      ((1 + k) / (1 - k) * ((1 + r) / (1 - r))) := by
    rw [hFhome]
    exact (eq23_4 hmc (s29_m_isKQCRS_symm ha)).1
  refine ⟨F, hFpos, ?_,
    (F.beltrami_supNorm_le_of_isKQCRS hFpos hFqc).trans
      (coefficient_bound_of_product hk0 hk1 hr0 hr1)⟩
  have H := (ContinuousMap.Homotopic.refl (a.marking.symm : C(a.X.carrier, Y))).comp
    (hhom.comp (ContinuousMap.Homotopic.refl (e : C(X, Y))))
  have hleft : (a.marking.symm : C(a.X.carrier, Y)).comp
      ((((SourceReferenceChange.marked e he m).marking.trans c :
        Y ≃ₜ a.X.carrier) : C(Y, a.X.carrier)).comp (e : C(X, Y))) =
      (F.toHomeomorph : C(X, Y)) := by
    ext x
    change a.marking.symm (c (m.marking (e.symm (e x)))) = F.toHomeomorph x
    rw [e.symm_apply_apply, hFhome]
    rfl
  have hright : (a.marking.symm : C(a.X.carrier, Y)).comp
      ((a.marking : C(Y, a.X.carrier)).comp (e : C(X, Y))) = (e : C(X, Y)) := by
    ext x
    exact a.marking.symm_apply_apply (e x)
  rw [hleft, hright] at H
  exact H

end LowDimensionalTopology.Geometry.Teichmuller
