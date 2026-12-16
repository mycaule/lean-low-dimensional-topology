/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalLastPairAxisAlternationProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedSelectedFootWords
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRawFootPhaseFormula
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGeometricPhase
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeDomain

/-!
# Analyticity of the original geometric Fenchel–Nielsen phases

For each original cuff, two fixed neighboring source words realize its
literal selected feet on every marked target.  Their actual normalized
heights are the positive square roots of the raw off-diagonal entry ratios.
The SAME main word gives the complete original BV period.  Analytic raw
entry germs therefore give the literal phase on the whole original open
Fricke image, with the exact zero extension of the registered contract.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}

/-- The literal original geometric BV phase, with its exact original zero
extension, is real analytic at every point of the WHOLE Fricke image. -/
theorem originalFNGeometricPhase_analyticOnNhd
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m)) :
    ∀ j, AnalyticOnNhd ℝ (originalFNGeometricPhaseZeroExtension D₀ hg hgenus hA j)
      (nativeFrickeImage hA) := by
  classical
  have hopen := (nativeFrickeImage_domain R hg hgenus hA).1
  intro j x₀ hx₀
  obtain ⟨t₀, ht₀⟩ := hx₀
  obtain ⟨m₀, rfl⟩ := Quotient.exists_rep t₀
  let P₀ := chosenCanonicalModel hA m₀
  let a := flattenFirstBookData P₀.firstBookCoordinates
  have ha : a = x₀ := (finiteFrickeCoordinates_eq_model hA P₀).symm.trans ht₀
  have haImage : a ∈ nativeFrickeImage hA := ⟨TeichmullerSpace.mk m₀, finiteFrickeCoordinates_eq_model hA P₀⟩
  obtain ⟨w, neighbors, hgeometry⟩ := D₀.exists_fixed_selected_foot_words hg hgenus e j
  obtain ⟨Dbase, _tbase, _hbase, htbase, _hcovbase, _hfeetbase⟩ := hgeometry m₀ P₀
  obtain ⟨ε, W, E, hε, _hW, _hE, hC, hL, hnear⟩ :=
    exists_canonicalLocal_analytic_all_word_parameters P₀ w htbase
  let L : (Fin (6 * g - 6) → ℝ) → ℝ := fun x => rawHyperbolicLogPeriod (ε • W x w)
  let C := fun (s : Fin 2) (x : Fin (6 * g - 6) → ℝ) =>
    (E x)⁻¹.val * W x (neighbors s) * (E x).val
  let y := fun (s : Fin 2) (x : Fin (6 * g - 6) → ℝ) => Real.sqrt (-C s x 0 1 / C s x 1 0)
  let F := fun x : Fin (6 * g - 6) → ℝ =>
    (Circle.exp (2 * Real.pi / L x * (Real.log (y 1 x) - Real.log (y 0 x))) : ℂ)
  have hvalue (x : Fin (6 * g - 6) → ℝ)
      (hx : 0 < rawHyperbolicEigenMinus (ε • W x w) ∧
        rawHyperbolicEigenMinus (ε • W x w) < rawHyperbolicEigenPlus (ε • W x w) ∧
        (E x)⁻¹.val * (ε • W x w) * (E x).val =
          !![rawHyperbolicEigenPlus (ε • W x w), 0; 0, rawHyperbolicEigenMinus (ε • W x w)] ∧
        ∀ (n : MarkedRiemannSurface.{0, 0} R) (Q : NormalizedCanonicalFuchsianModel hg e n),
          flattenFirstBookData Q.firstBookCoordinates = x →
          ∀ v : FreeGroup (StandardLabels g), ∃ r : ℝ, r ≠ 0 ∧ W x v = r •
            (FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) v).val)
      (n : MarkedRiemannSurface.{0, 0} R) (Q : NormalizedCanonicalFuchsianModel hg e n)
      (hcoord : flattenFirstBookData Q.firstBookCoordinates = x) :
      0 < L x ∧ (∀ s, C s x 1 0 ≠ 0 ∧ 0 < -C s x 0 1 / C s x 1 0) ∧
        originalFNGeometricPhaseZeroExtension D₀ hg hgenus hA j x = F x := by
    obtain ⟨D, t, hS, htS, hcov, hfeet⟩ := hgeometry n Q
    let S := FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) w
    let B := fun s : Fin 2 => FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z)) (neighbors s)
    choose hB htB u z N hu _hne horthS horthB haxes using hfeet
    obtain ⟨r₀, hr₀, hraw₀⟩ :=
      hx.2.2.2 n Q hcoord w
    have hn (s : Fin 2) :=
      hx.2.2.2 n Q hcoord (neighbors s)
    choose r hr hraw using hn
    have hεr : ε * r₀ ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hr₀
    have hrawε : ε • W x w = (ε * r₀) • S.val := by rw [hraw₀, smul_smul]
    let := n.surface.toRiemannAtlas.toChartedSpace
    obtain ⟨Γ, hΓ, hpΓ⟩ := Q.model.exists_halfPlaneCover_uniformization
    have hSΓ : S ∈ Γ := (hΓ S).mpr (canonicalWord_preserves_halfPlaneCover Q w)
    obtain ⟨hpos, hbranches, hphase⟩ := original_cuff_phase_eq_raw_neighbor_formula
      (D.cuff j) (D.simple j) hpΓ S (E x) hSΓ hS htS hcov B hB htB
      (fun s => D.foot (j, s)) u N hu horthS (fun s => ⟨z s, horthB s⟩) haxes
      (ε • W x w) (fun s => W x (neighbors s)) (ε * r₀) r
      (rawHyperbolicEigenPlus (ε • W x w)) (rawHyperbolicEigenMinus (ε • W x w))
      hεr hrawε hr hraw hx.1 hx.2.1 hx.2.2.1
    have hfinite : finiteFrickeCoordinates hA (TeichmullerSpace.mk n) = x :=
      (finiteFrickeCoordinates_eq_model hA Q).trans hcoord
    have hxImage : x ∈ nativeFrickeImage hA := ⟨TeichmullerSpace.mk n, hfinite⟩
    have hactual : originalFNGeometricPhase D₀ hg hgenus hA ⟨x, hxImage⟩ j = D.phase j := by
      simpa only [hfinite] using
        originalFNGeometricPhase_coordinates D₀ hg hgenus hA n Q.model D t j
    refine ⟨hpos, hbranches, ?_⟩
    rw [originalFNGeometricPhaseZeroExtension, dite_eq_left hxImage]
    exact congrArg (fun c : Circle => (c : ℂ)) (hactual.trans hphase)
  have hbase := hvalue a hnear.self_of_nhds m₀ P₀ rfl
  have hy (s : Fin 2) : AnalyticAt ℝ (y s) a := by
    have hr : AnalyticAt ℝ (fun x => -C s x 0 1 / C s x 1 0) a :=
      (hC (neighbors s) 0 1).neg.div (hC (neighbors s) 1 0) (hbase.2.1 s).1
    exact (hr.contDiffAt.sqrt (hbase.2.1 s).2.ne').analyticAt
  have hF : AnalyticAt ℝ F a := analyticAt_log_height_twist_phase hL (hy 0) (hy 1) hbase.1
    (Real.sqrt_pos.mpr (hbase.2.1 0).2) (Real.sqrt_pos.mpr (hbase.2.1 1).2)
  rw [← ha]
  apply hF.congr
  filter_upwards [hnear, hopen.mem_nhds haImage] with x hx hxImage
  obtain ⟨t, ht⟩ := hxImage
  obtain ⟨n, rfl⟩ := Quotient.exists_rep t
  let Q := chosenCanonicalModel hA n
  have hcoord : flattenFirstBookData Q.firstBookCoordinates = x :=
    (finiteFrickeCoordinates_eq_model hA Q).symm.trans ht
  exact (hvalue x hx n Q hcoord).2.2.symm

open scoped Classical in
/-- The complete original registered FN phase contract: compatible actual
families exist, all representative and geometric choices are independent,
and the literal original phases are analytic on the whole Fricke image. -/
theorem originalFNTwistPhaseAnalytic_proved
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m)) :
    ∃ A : OriginalFNGeometricFamily hA D₀,
      (∀ m n : MarkedRiemannSurface.{0, 0} R, MarkedRiemannSurface.Equivalent m n →
        ∀ j, (A m).1.phase j = (A n).1.phase j) ∧
      (∀ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D),
        ∀ j, (A m).1.phase j = D.phase j) ∧
      ∀ j, AnalyticOnNhd ℝ
        (fun x : Fin (6 * g - 6) → ℝ =>
          if hx : x ∈ nativeFrickeImage hA then
            (originalFNFamilyPhase hA D₀ A ⟨x, hx⟩ j : ℂ) else 0)
        (nativeFrickeImage hA) :=
  (originalFNTwistPhaseAnalytic_iff_geometricPhase_analytic D₀ hg hgenus hA).mpr
    (originalFNGeometricPhase_analyticOnNhd D₀ hg hgenus hA)

end LowDimensionalTopology.Geometry.Teichmuller
