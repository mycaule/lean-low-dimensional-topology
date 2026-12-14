/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPeriodicDisplacement
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularTransversePeriod
public import LowDimensionalTopology.Geometry.Teichmuller.LiftedCrossingLengthMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullTurnSelfMarking
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeGeodesicLengthWordCovers

/-! The full marked length of every geometric transverse class on the
actual angular deformation. Raw coefficients identify the marked class
pointwise, while all distances use a single normalized family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)


open MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- A genuine transverse class has a strictly convex proper length with one
minimum. The measured geodesic may cross the given simple cuff repeatedly. -/
theorem originalCuff_transverse_length_of_raw_coefficient
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q τ : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hne : range τ.curve ≠ range q.curve)
    (hinter : (range τ.curve ∩ range q.curve).Nonempty)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (f : ℝ → ℝ) (hc : Continuous f)
    (hraw : let := R.toRiemannAtlas.toChartedSpace
      ∀ t, ∃ (μ : LiZhongQC.MarkedRS X) (n : MarkedRiemannSurface.{0, 0} R),
        Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) μ =
          TeichmullerSpace.toSource R (TeichmullerSpace.mk n) ∧
        (LiZhongQC.s27u_liftCoeff (LiZhongQC.adjustProjection M.halfPlaneCover Q) μ.marking =ᵐ[
          volume.restrict LiZhongQC.upperHalf] rightCosetCoefficientSum (canonicalBandWidth s hs)
            (Γ.map (MulAut.conj Q).toMonoidHom) s t) ∧
        f t = markedGeodesicLength R (Nat.succ_le_of_lt hg) hR τ.toLoop (TeichmullerSpace.mk n)) :
    StrictConvexOn ℝ univ f ∧ IsProperMap f ∧ ∃! s : ℝ, ∀ r : ℝ, f s ≤ f r := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  let θ := canonicalBandWidth s hs
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ := LiZhongQC.adjustProjection_isUniformization hp Q
  let : Countable ΓQ :=
    (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hpQ)).to_subtype
  have hsep := originalCuff_angular_one_support_of_covers q hq hp A Q s hs hAΓ hcov hQA
  obtain ⟨μ', F, hMF⟩ := exists_actual_angular_marked_family R hpQ θ s hsep
  obtain ⟨δ, _hγzero, hγclass⟩ := exists_angular_native_class_path R hg hR hpQ θ s hsep
  have htrace := originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA
  obtain ⟨D, hDΓ, hD, htD, γ, d, hd, B, hB, hcovD, hγ, haxis, hperiod, hτ, hbase, hneL⟩ :=
    exists_original_transverse_axis_period q τ hne hinter hp Q htrace
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine (stripClock_isHGeodesicParam B).2
  have hdis : L ≠ hHyperbolicAxis D hD htD := by
    intro he
    exact hneL (haxis.trans (he ▸ hL))
  have hcross : (L.carrier ∩ (hHyperbolicAxis D hD htD).carrier).Nonempty :=
    ⟨γ 0, hL.symm ▸ hbase, haxis ▸ mem_range_self 0⟩
  have hactual (t : ℝ) :
      (∀ u, f t ≤ dist (F t (stripClock B u)) (F t (D • stripClock B u))) ∧
      ∃ u, f t = dist (F t (stripClock B u)) (F t (D • stripClock B u)) := by
    obtain ⟨μ, n, hclass, hcoeff, hn⟩ := hraw t
    have hrawclass : Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) μ =
        Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (μ' t) :=
      (hγclass t μ hcoeff).trans (hγclass t (μ' t) (hMF t).2.2.2).symm
    obtain ⟨Fs, hFs, hhom, hsame⟩ := exists_same_target_native_marking R hg hR (μ' t)
    let n' := MarkedRiemannSurface.ofSourceRepresentative (R := R) (μ' t) Fs hFs
    have hnn : TeichmullerSpace.mk n = TeichmullerSpace.mk n' := by
      apply TeichmullerSpace.toSource_injective R
      exact hclass.symm.trans (hrawclass.trans hsame.symm)
    obtain ⟨N, hN⟩ := exists_hyperbolicSurfaceModel_of_uniformization
      (μ' t).X.toNative.toRiemannSurface
      (NormalizedCoefficientTransport.source_uniformization_toNative (μ' t).X (hMF t).2.1)
    have he := markedGeodesicLength_mk_eq_freeLength_of_freelyHomotopic R hg hR τ.toLoop n' N
      ⟨(μ' t).marking τ.toLoop.1, τ.toLoop.2.map (μ' t).marking.continuous⟩
      (LiZhongQC.s30b_fh_of_homotopic hhom.symm τ.toLoop)
    rw [hN] at he
    rw [hn, hnn, he]
    exact lifted_freeHomotopyLength_eq_attained_displacement hpQ (hMF t).2.1
      (μ' t).marking (F t) (hMF t).2.2.1.1 D hDΓ hD htD τ.toLoop hcovD L hdis hcross
        (stripClock B) hL.symm
  have ho := ((originalCuff_raw_chart_topology q hq hp A Q s hs hAΓ hcov hQA
    (μ' 0).marking 0).1 0).1
  exact originalCuff_periodic_displacement_minimum q τ hq hne Q hpQ s hs htrace ho
    (originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA)
    D B hDΓ hB γ hγ d hd hperiod hτ hbase F
    (fun t => originalCuff_isAngularPlaneLift q hq hp A Q s hs hAΓ hcov hQA
      (μ' t).X (μ' t).marking (F t) t (hMF t).1 (hMF t).2.1)
    f hc (fun t => (hactual t).1) (fun t => (hactual t).2)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
