/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedWordRealBranch

/-! The prescribed original full real branch is compared with the genuine
fixed-word log-height separation. Their difference is one fixed integer
number of complete turns on the whole original Fricke image. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}

/-- From the original geometric compatibility and original full real lift,
produce one fixed-word analytic real separation, one global integer shift,
and exact equivalence of equality of their REAL values. No integer or
word-separation identification is assumed. -/
theorem OriginalFNRealization.exists_fixed_word_real_twist_compatible_branch
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (hgenus : R.HasGenus g)
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ n : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA n))
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (n : MarkedRiemannSurface.{0, 0} R)
      (P : HyperbolicSurfaceModel n.surface.toRiemannSurface)
      (D : OriginalFNRealization P inc) (_t : OriginalFNMarkedTransport D₀ n D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
        ⟨TeichmullerSpace.mk n, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j)
    (j : Fin (3 * g - 3)) :
    ∃ (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g))
      (ψ : (Fin (6 * g - 6) → ℝ) → ℝ) (k : ℤ),
      AnalyticOnNhd ℝ ψ (nativeFrickeImage hA) ∧
      (∀ x : nativeFrickeImage hA,
        Circle.exp (ψ x) = originalFNGeometricPhase D₀ hg hgenus hA hAlt x j) ∧
      (∀ x : nativeFrickeImage hA, Θ x j = ψ x + (k : ℝ) * (2 * Real.pi)) ∧
      (∀ x y : nativeFrickeImage hA, Θ x j = Θ y j ↔ ψ x = ψ y) ∧
      ∀ (n : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e n)
        (E : Matrix.SpecialLinearGroup (Fin 2) ℝ) (q p m : ℝ),
        q ≠ 0 → 0 < m → m < p →
        E⁻¹.val * (q • (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w).val) *
          E.val = !![p, 0; 0, m] →
        ψ (flattenFirstBookData P.firstBookCoordinates) =
          let C := fun s => E⁻¹.val *
            (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v s)).val * E.val
          2 * Real.pi / Real.log (p / m) *
            (Real.log (Real.sqrt (-C 1 0 1 / C 1 1 0)) -
              Real.log (Real.sqrt (-C 0 0 1 / C 0 1 0))) := by
  classical
  obtain ⟨w, v, ψ, hψa, hψexp, hformula⟩ :=
    D₀.exists_fixed_word_real_twist hgenus hA hAlt j
  have hdomain := nativeFrickeImage_domain R hg hgenus hA hAlt
  let : ConnectedSpace (nativeFrickeImage hA) := isConnected_iff_connectedSpace.mp hdomain.2.1
  have hφgeo (x : nativeFrickeImage hA) :
      φ x j = originalFNGeometricPhase D₀ hg hgenus hA hAlt x j := by
    obtain ⟨t, ht⟩ := x.property
    obtain ⟨n, rfl⟩ := Quotient.exists_rep t
    let A := originalFNGeometricFamily D₀ hg hgenus hA
    have hc := hφ n (chosenCanonicalModel hA n).model (A n).1 (A n).2 j
    have hgeo := originalFNGeometricPhase_coordinates D₀ hg hgenus hA hAlt
      n (chosenCanonicalModel hA n).model (A n).1 (A n).2 j
    have he : φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
        ⟨TeichmullerSpace.mk n, rfl⟩⟩ j =
      originalFNGeometricPhase D₀ hg hgenus hA hAlt
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
          ⟨TeichmullerSpace.mk n, rfl⟩⟩ j := hc.trans hgeo.symm
    have hfinite : finiteFrickeCoordinates hA (TeichmullerSpace.mk n) = x.val := ht
    simpa only [hfinite] using he
  let U : nativeFrickeImage hA → ℝ := fun x => Θ x j - ψ x
  have hψc : Continuous (fun x : nativeFrickeImage hA => ψ x.val) :=
    continuousOn_iff_continuous_domRestrict.mp hψa.continuousOn
  have hUc : Continuous U :=
    ((continuous_apply j).comp Θ.continuous).sub hψc
  have hUexp (x : nativeFrickeImage hA) : Circle.exp (U x) = 1 := by
    change Circle.exp (Θ x j - ψ x.val) = 1
    have hθ : Circle.exp (Θ x j) = φ x j := congrFun (hΘ j) x
    rw [Circle.exp_sub, hθ, hφgeo x, ← hψexp x, div_self']
  let x₀ : nativeFrickeImage hA :=
    ⟨finiteFrickeCoordinates hA (TeichmullerSpace.basePoint R),
      ⟨TeichmullerSpace.basePoint R, rfl⟩⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp (hUexp x₀)
  have hshift (x : nativeFrickeImage hA) : Θ x j = ψ x + (k : ℝ) * (2 * Real.pi) := by
    have h := (Circle.isCoveringMap_exp.const_of_comp hUc
      (fun a b => (hUexp a).trans (hUexp b).symm) x x₀).trans hk
    change Θ x j - ψ x.val = (k : ℝ) * (2 * Real.pi) at h
    linarith only [h]
  refine ⟨w, v, ψ, k, hψa, hψexp, hshift, ?_, hformula⟩
  intro x y
  rw [hshift x, hshift y, add_left_inj]

end LowDimensionalTopology.Geometry.Teichmuller
