/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawNativeFamily
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativePhaseLaw
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularTargetClassIdentification
public import LowDimensionalTopology.Geometry.Teichmuller.AngularTwistCanonicalCoefficientCurve
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNConditionalHomeomorph
public import LowDimensionalTopology.Geometry.Teichmuller.SourceMarking

/-! The complete original signed angular surgery marking. The SAME raw
QC family produces actual native pants, complete BV cuff lengths, target
selected shortest feet and the signed circle phases. Continuity fixes the
original real-angle branch, and the given coordinate homeomorphism
identifies the prescribed inverse-FN curve, with no geometric certificate
added to the original statement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Surfaces.HandlePresentation
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The entire original signed angular marking proposition, for every
original reference, full period and normalizer. The actual negative-real
seam germ, all-time raw coefficients and exact prescribed marked classes
are produced together. -/
theorem originalSignedAngularTwistMarkingRealization
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (n : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel n.surface.toRiemannSurface)
      (E : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D n E)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
        ⟨TeichmullerSpace.mk n, rfl⟩⟩ k = E.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    (hF : IsHomeomorph (originalFNRealCoordinateMap R hg hgenus hA D Θ))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (j : Fin (3 * g - 3)) (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let := R.toRiemannAtlas.toChartedSpace
    let := nativeFrickeTopology hA
    let q := D.cuff j
    let L := q.length.toReal
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
    let θ := AngularTwist.canonicalBandWidth s hs
    let F := originalFNRealCoordinateMap R hg hgenus hA D Θ
    let x₀ := nativeFrickeHomeomorph hA (TeichmullerSpace.basePoint R)
    let lengths₀ := (F x₀).1
    let angles₀ := (F x₀).2
    ∀ (γ : C(ℝ, TeichmullerSpace.{0, 0} R)),
      (∀ ξ : ℝ,
        F (nativeFrickeHomeomorph hA (γ ξ)) =
          (lengths₀, Function.update angles₀ j ξ)) →
      ∃ (b : Fin 2) (v : C(I, ℍ)),
        (∀ u : I, pQ (v u) =
          (D.pants (inc.copy (j, b)).1).projection ((D.seam (j, b)).curve u)) ∧
        (v 0 : ℂ).re = 0 ∧
        (∃ δ : ℝ, 0 < δ ∧
          ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < δ → (v u : ℂ).re < 0) ∧
        let sideSign : ℝ := if b = 0 then 1 else -1
        ∃ m : ℝ → LiZhongQC.MarkedRS X,
          (∀ t : ℝ,
            Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (m t) =
              TeichmullerSpace.toSource R
                (γ (angles₀ j + sideSign * (2 * Real.pi / L) * t))) ∧
          ∀ t : ℝ,
            LiZhongQC.s27u_liftCoeff pQ (m t).marking =ᵐ[
                volume.restrict LiZhongQC.upperHalf]
              AngularTwist.rightCosetCoefficientSum θ ΓQ s t := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := nativeFrickeTopology hA
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  let θ := canonicalBandWidth s hs
  dsimp only
  intro γ hγ
  obtain ⟨b, v, hb, hv, hv₀, hneg, μ, F, hMF⟩ :=
    OriginalFNRealization.exists_left_seam_actual_angular_markings
      D hp j A Q s hs hAΓ hcov hQA
  refine ⟨b, v, hv, hv₀, hneg, μ, ?_, fun t => (hMF t).2.2.2⟩
  obtain ⟨Fs, hFs, N, E, u, F0, _hmark, hnclass, _hmap, _hcomponent,
      hK, _hcl, hproj, hlabel, _hclosed, _htrace, hlength, hfree⟩ :=
    OriginalFNRealization.exists_raw_angular_native_family R hg hgenus hA
      D j hp A Q s hs hAΓ hcov hQA μ F (fun t => (hMF t).1) (fun t => (hMF t).2.1)
  let n := fun t => MarkedRiemannSurface.ofSourceRepresentative (R := R) (μ t) (Fs t) (hFs t)
  let a : ℝ := (if b = 0 then 1 else -1) * (2 * Real.pi / (D.cuff j).length.toReal)
  have hphase (t : ℝ) (k : Fin (3 * g - 3)) :
      (E t).phase k = if k = j then D.phase k * Circle.exp (a * t) else D.phase k :=
    OriginalFNRealization.raw_angular_phases_of_topological_pants_matching
      D j b hb hp A Q s hs hAΓ hcov hQA (μ t).X (μ t).marking (F t) t
      (hMF t).1 (hMF t).2.1 (N t) (E t) (hfree t) (F0 t) (hK t) (hproj t) (hlabel t) k
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ := LiZhongQC.adjustProjection_isUniformization hp Q
  obtain ⟨δ, hδ₀, hδclass⟩ := exists_angular_fricke_class_path R hg hgenus hA hpQ θ s
    (originalCuff_angular_one_support_of_covers (D.cuff j) (D.simple j)
      hp A Q s hs hAΓ hcov hQA)
  have hnδ (t : ℝ) : TeichmullerSpace.mk (n t) = δ t := by
    apply TeichmullerSpace.toSource_injective R
    exact (hnclass t).trans (hδclass t (μ t) (hMF t).2.2.2)
  have hclass := originalFN_class_path_eq_inverse_of_target_pants R hg hgenus hA D
    φ Θ hφ hΘ hF j a δ γ hδ₀ n N E u hnδ hlength hphase hγ
  intro t
  exact (hδclass t (μ t) (hMF t).2.2.2).trans
    (congrArg (TeichmullerSpace.toSource R) (hclass t))

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
