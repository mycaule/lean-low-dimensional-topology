module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalOrdinaryBoundaryArea
public import LowDimensionalTopology.Geometry.Fuchsian.Axis.CyclicAxisFundamentalDomains
public import LowDimensionalTopology.External.LiZhongQC.Ch01.S04_ModulusExtremalLength

/-! Each side of the axis in an actual cyclic hyperbolic quotient has
infinite original density area, detected by a wandering ideal neighbourhood. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups DiscreteGroups.Action

private theorem dilation_radial_annulus_wandering (L : ℝ) (hL : 0 < L) (n : ℤ) (hn : n ≠ 0) :
    Disjoint ((stableAxisDilation L ^ n).val ''
      (((↑) : ℂ → ExtendedComplex) '' LiZhongQC.annulus 1 (Real.exp L)))
      (((↑) : ℂ → ExtendedComplex) '' LiZhongQC.annulus 1 (Real.exp L)) := by
  apply disjoint_left.mpr
  rintro y ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨w, hw, he⟩
  have hwz : w = (Real.exp ((n : ℝ) * L) : ℂ) * z :=
    OnePoint.coe_injective (he.trans (stableAxisDilation_zpow_coe L n z))
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz.1
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans hw.1
  have hzlog : 0 < Real.log ‖z‖ ∧ Real.log ‖z‖ < L :=
    ⟨Real.log_pos hz.1, (Real.log_lt_iff_lt_exp hz0).mpr hz.2⟩
  have hwlog : 0 < Real.log ‖w‖ ∧ Real.log ‖w‖ < L :=
    ⟨Real.log_pos hw.1, (Real.log_lt_iff_lt_exp hw0).mpr hw.2⟩
  have hlog : Real.log ‖w‖ = (n : ℝ) * L + Real.log ‖z‖ := by
    rw [hwz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_ne_zero _) hz0.ne', Real.log_exp]
  have hnlt : (n : ℝ) < 1 := by nlinarith
  have hngt : (-1 : ℝ) < n := by nlinarith
  have hnlt' : n < 1 := by exact_mod_cast hnlt
  have hngt' : -1 < n := by exact_mod_cast hngt
  exact hn (by omega)

set_option backward.isDefEq.respectTransparency false in
/-- The radial fundamental strip supplies an injective ideal neighbourhood
on either specified side of the same normalized cyclic axis. -/
theorem HyperbolicSurfaceModel.areaMeasure_normalized_halfPlane_eq_top
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (Q : complexMobiusGroup) (hQ : Q.val '' extendedUnitDisc = openHalfPlaneSet)
    (L : ℝ) (hL : 0 < L)
    (hgroup : Actions.subgroupConjugate Q M.group = Subgroup.zpowers (stableAxisDilation L))
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    M.areaMeasure (M.discCover '' {z : extendedUnitDisc |
      0 < ε * (geometricHalfPlaneChart (originalHyperbolicDiscGroup M).asFuchsianDisc Q hQ z).re}) = ⊤ := by
  let E := geometricHalfPlaneChart (originalHyperbolicDiscGroup M).asFuchsianDisc Q hQ
  let T : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp L ∧ 0 < ε * z.re}
  let O : Set ExtendedComplex := ((↑) : ℂ → ExtendedComplex) '' T
  let N : Set ExtendedComplex := Q.val ⁻¹' O
  have hTo : IsOpen T := by
    change IsOpen ({z : ℂ | 1 < ‖z‖} ∩ ({z : ℂ | ‖z‖ < Real.exp L} ∩ {z : ℂ | 0 < ε * z.re}))
    apply (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter ?_)
    exact isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  have hOo : IsOpen O := OnePoint.isOpenMap_coe _ hTo
  have hNo : IsOpen N := hOo.preimage (mobiusBoundaryHomeomorph Q).continuous
  have hwand : ∀ g : M.group, g ≠ 1 → Disjoint (g.val.val '' N) N := by
    intro g hg
    have hmem : Q * g.val * Q⁻¹ ∈ Subgroup.zpowers (stableAxisDilation L) := by
      rw [← hgroup]
      exact (Actions.mem_subgroupConjugate_iff _ _ _).mpr ⟨g.val, g.property, rfl⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hn0 : n ≠ 0 := by
      intro hn0
      apply hg
      apply Subtype.ext
      change g.val = (1 : complexMobiusGroup)
      have he : Q * g.val * Q⁻¹ = 1 := by rw [← hn, hn0, zpow_zero]
      have h := congrArg (fun f => Q⁻¹ * f * Q) he
      simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, inv_mul_cancel, mul_one, one_mul] using h
    apply disjoint_left.mpr
    rintro y ⟨z, hz, rfl⟩ hy
    have hzO : Q.val z ∈ O := hz
    have hyO : Q.val (g.val.val z) ∈ O := hy
    have hOsub : O ⊆ ((↑) : ℂ → ExtendedComplex) '' LiZhongQC.annulus 1 (Real.exp L) :=
      image_mono (fun _ h => ⟨h.1, h.2.1⟩)
    apply disjoint_left.mp (dilation_radial_annulus_wandering L hL n hn0) _ (hOsub hyO)
    refine ⟨Q.val z, hOsub hzO, ?_⟩
    rw [hn]
    change (Q * g.val * Q⁻¹) • (Q • z) = Q • (g.val • z)
    simp only [mul_smul, inv_smul_smul]
  let p : ℝ := ε * Real.exp (L / 2)
  have hpNorm : ‖(p : ℂ)‖ = Real.exp (L / 2) := by
    rcases hε with rfl | rfl <;>
      simp only [p, one_mul, neg_one_mul, Complex.ofReal_neg, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpSign : 0 < ε * p := by
    rcases hε with rfl | rfl <;> simpa only [p, one_mul, neg_one_mul, neg_neg] using Real.exp_pos (L / 2)
  have hp : (p : ℂ) ∈ T := by
    change 1 < ‖(p : ℂ)‖ ∧ ‖(p : ℂ)‖ < Real.exp L ∧ 0 < ε * p
    rw [hpNorm]
    exact ⟨Real.one_lt_exp_iff.mpr (by linarith), Real.exp_lt_exp.mpr (by linarith), hpSign⟩
  have hpN : Q.val.symm ((p : ℂ) : ExtendedComplex) ∈ N := by
    change Q.val (Q.val.symm _) ∈ O
    rw [Q.val.apply_symm_apply]
    exact ⟨p, hp, rfl⟩
  have hsub : (Subtype.val ⁻¹' N : Set extendedUnitDisc) ⊆ {z | 0 < ε * (E z).re} := by
    intro z hz
    obtain ⟨u, hu, hue⟩ := hz
    have huE : u = (E z : ℂ) := OnePoint.coe_injective
      (hue.trans (geometricHalfPlaneChart_extended (originalHyperbolicDiscGroup M).asFuchsianDisc Q hQ z).symm)
    change 0 < ε * (E z : ℂ).re
    rw [← huE]
    exact hu.2.2
  have harea := M.areaMeasure_wandering_boundary_neighborhood Q hQ N hNo hwand p hpN
  exact top_unique (harea ▸ measure_mono (image_mono hsub))

end LowDimensionalTopology.Geometry.Surfaces
