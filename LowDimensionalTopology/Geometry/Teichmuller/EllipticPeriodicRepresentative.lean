module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeComplexMinimizers
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.HurwitzBound
public import Mathlib.GroupTheory.OrderOfElement

/-! A zero attained modular displacement has an actual periodic representative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers

open Surfaces LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

local notation "AutR" =>
  @SourceQCModular.Aut X _ R.toRiemannAtlas.toChartedSpace R.toRiemannAtlas.isManifold

/-- Ellipticity gives a genuine positive periodic map in the original homotopy
class, using the finite conformal automorphism group at a minimizing structure. -/
theorem exists_positive_periodic_of_isElliptic
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (q : AutR)
    (helliptic : let := R.toRiemannAtlas.toChartedSpace
      let := R.toRiemannAtlas.isManifold
      IsElliptic R (SourceQCModular.mk q)) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∃ h : X ≃ₜ X, IsOrientationPreservingRS h ∧ IsOfFinOrder h ∧
      ContinuousMap.Homotopic (SourceQCModular.continuousMap q)
        (ContinuousMap.ofClass h) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.compactSpace
  obtain ⟨hzero, p, hp⟩ := helliptic
  obtain ⟨σ, hσ⟩ := PositiveComplexStructure.point_surjective (R := R) hg hgenus p
  obtain ⟨h, hqc, hhom, hd⟩ := displacement_attained R hg hgenus q σ
  have hlog : Real.log (σ.nativeDilatation h).toReal = 0 := by
    rw [← hd, hσ, ← hp, hzero]
  have hreal : (σ.nativeDilatation h).toReal = 1 := by
    rcases Real.log_eq_zero.mp hlog with hz | hz | hz
    · exact False.elim (not_le_of_gt zero_lt_one
        (hz ▸ σ.one_le_nativeDilatation_toReal h hqc))
    · exact hz
    · exact False.elim (by
        have := σ.one_le_nativeDilatation_toReal h hqc
        linarith)
  have hdil : σ.nativeDilatation h = 1 := by
    rw [← ENNReal.ofReal_toReal (σ.nativeDilatation_ne_top h hqc), hreal]
    simp
  have han : RiemannAnalyticMap σ.surface.toRiemannAtlas σ.surface.toRiemannAtlas h := by
    apply (analyticHomeomorph_iff_sourceBiholomorphic _ _ h).mpr
    let := σ.surface.toRiemannAtlas.toChartedSpace
    let := σ.surface.toRiemannAtlas.isManifold
    exact (isKQCRS_one_iff h).mp (utm_isKQCRS_one_of_maxDil hqc hdil)
  have hfinite := (σ.surface.automorphismGroup_finite_card_le hg hgenus).1
  let : Finite σ.surface.toRiemannAtlas.analyticAutomorphismSubgroup := hfinite
  let a : σ.surface.toRiemannAtlas.analyticAutomorphismSubgroup := ⟨h, han⟩
  have hperiodic : IsOfFinOrder h :=
    σ.surface.toRiemannAtlas.analyticAutomorphismSubgroup.subtype.isOfFinOrder
      (isOfFinOrder_of_finite a)
  let H := SmoothSurfaceEquiv.ofConformalHomeomorph σ.surface.toRiemannSurface
    σ.surface.toRiemannSurface h han
  let back := σ.identity.trans (H.trans σ.identity.symm)
  have hpositive : IsOrientationPreservingRS h := by
    have hbackor : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas
        back.toHomeomorph :=
      ((PreservesComplexOrientation.homeomorph_symm σ.identity.toHomeomorph
        σ.orientation_preserving).comp
          (analyticHomeomorph_preservesComplexOrientation h han) h.continuous).comp
        σ.orientation_preserving σ.identity.toHomeomorph.continuous
    have hback : IsQCRS back.toHomeomorph := back.isQCRS_of_compact hbackor
    have heq : back.toHomeomorph = h := by
      change σ.identity.toHomeomorph.trans
        (h.trans σ.identity.toHomeomorph.symm) = h
      rw [σ.identity_map]
      rfl
    rw [heq] at hback
    exact s28q_isOrientationPreservingRS_of_isQCRS hback
  exact ⟨h, hpositive, hperiodic, hhom.symm⟩

end LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
