/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawNativeFamily
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativePhaseLaw
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTargetPhaseClassConsumer
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSignedAngularQCRealization

/-! Construct actual continuous angular class paths with their exact
full real FN coordinate lines. The raw QC family, negative original seam
germ, native target geometry, full lengths and circle phases are produced.
Continuity fixes the original real branch. No real-coordinate injectivity,
homeomorphism, rigidity, or gluing realization premise is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Surfaces.HandlePresentation
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
variable (D : OriginalFNRealization M inc)

/-- Actual target lengths and circle phases along a continuous marked
path determine its complete real coordinate line. No injectivity or
surjectivity property of the real coordinate map is required. -/
theorem originalFN_coordinates_of_target_pants_path
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (E : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D m E)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = E.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    (j : Fin (3 * g - 3)) (a : ℝ) :
    let := nativeFrickeTopology hA
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
    ∀ (δ : C(ℝ, TeichmullerSpace.{0, 0} R)), δ 0 = TeichmullerSpace.basePoint R →
      ∀ (n : ℝ → MarkedRiemannSurface.{0, 0} R)
        (N : ∀ t, HyperbolicSurfaceModel (n t).surface.toRiemannSurface)
        (E : ∀ t, OriginalFNRealization (N t) inc)
        (_u : ∀ t, OriginalFNMarkedTransport D (n t) (E t)),
        (∀ t, TeichmullerSpace.mk (n t) = δ t) →
        (∀ t k, ((E t).cuff k).length = (D.cuff k).length) →
        (∀ t k, (E t).phase k =
          if k = j then D.phase k * Circle.exp (a * t) else D.phase k) →
        ∀ t, F (nativeFrickeHomeomorph hA hAlt (δ t)) =
          ((F x₀).1, Function.update (F x₀).2 j ((F x₀).2 j + a * t)) := by
  let := nativeFrickeTopology hA
  let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D Θ
  let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
  dsimp only
  intro δ hδ₀ n N E u hn hlength hphase
  have hcoordinates := originalFNRealCoordinateMap_analytic_and_coordinates_from_reference
    R hg hgenus hA hAlt D φ Θ hφ hΘ
  have hx (t : ℝ) : nativeFrickeHomeomorph hA hAlt (δ t) =
      ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk (n t)),
        ⟨TeichmullerSpace.mk (n t), rfl⟩⟩ :=
    Subtype.ext (congrArg (finiteFrickeCoordinates hA) (hn t).symm)
  have hlen (t : ℝ) (k : Fin (3 * g - 3)) :
      ((F (nativeFrickeHomeomorph hA hAlt (δ t))).1 k : ℝ) = ((E t).cuff k).length.toReal := by
    rw [hx t]
    exact (hcoordinates.2 (n t) (N t) (E t) (u t) k).1
  have hph (t : ℝ) (k : Fin (3 * g - 3)) :
      φ (nativeFrickeHomeomorph hA hAlt (δ t)) k = (E t).phase k := by
    rw [hx t]
    exact hφ (n t) (N t) (E t) (u t) k
  have hbaseLen (k : Fin (3 * g - 3)) : ((F x₀).1 k : ℝ) = (D.cuff k).length.toReal := by
    have hh := hlen 0 k
    rw [hδ₀] at hh
    exact hh.trans (congrArg ENNReal.toReal (hlength 0 k))
  have hbasePhase (k : Fin (3 * g - 3)) : φ x₀ k = D.phase k := by
    have hh := hph 0 k
    rw [hδ₀] at hh
    have hp₀ := hphase 0 k
    simp only [mul_zero, Circle.exp_zero, mul_one, ite_self] at hp₀
    exact hh.trans hp₀
  let x : C(ℝ, nativeFrickeImage hA) :=
    ⟨fun t => nativeFrickeHomeomorph hA hAlt (δ t),
      (nativeFrickeHomeomorph hA hAlt).continuous.comp δ.continuous⟩
  have hx₀ : x 0 = x₀ := congrArg (nativeFrickeHomeomorph hA hAlt) hδ₀
  apply originalFNRealCoordinateMap_eq_update_of_circle_path
    R hg hgenus hA hAlt D φ Θ hΘ x₀ x hx₀ j a
  · intro t
    funext k
    apply Subtype.ext
    exact (hlen t k).trans ((congrArg ENNReal.toReal (hlength t k)).trans (hbaseLen k).symm)
  · intro t k
    change φ (nativeFrickeHomeomorph hA hAlt (δ t)) k =
      if k = j then φ x₀ k * Circle.exp (a * t) else φ x₀ k
    rw [hph t k, hbasePhase k]
    exact hphase t k

set_option backward.isDefEq.respectTransparency false in
/-- Construct a genuine continuous raw angular path whose full real FN
coordinates are exactly the signed affine coordinate line through the
reference. Every geometric input is constructed from the prescribed full
cuff and raw coefficient; no coordinate homeomorphism is assumed. -/
theorem OriginalFNRealization.exists_constructed_angular_coordinate_path
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (n : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel n.surface.toRiemannSurface)
      (E : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D n E)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
        ⟨TeichmullerSpace.mk n, rfl⟩⟩ k = E.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (j : Fin (3 * g - 3)) (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let := R.toRiemannAtlas.toChartedSpace
    let := nativeFrickeTopology hA
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
    let lengths₀ := (F x₀).1
    let angles₀ := (F x₀).2
    ∃ (b : Fin 2) (v : C(I, ℍ)) (δ : C(ℝ, TeichmullerSpace.{0, 0} R))
      (μ : ℝ → LiZhongQC.MarkedRS X),
      OriginalFNCopyLeftGerm D j b ∧
      (∀ u : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) =
        (D.pants (inc.copy (j, b)).1).projection ((D.seam (j, b)).curve u)) ∧
      (v 0).re = 0 ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < ε → (v u).re < 0) ∧
      δ 0 = TeichmullerSpace.basePoint R ∧
      (∀ t, Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (μ t) = TeichmullerSpace.toSource R (δ t)) ∧
      (∀ t, LiZhongQC.s27u_liftCoeff (LiZhongQC.adjustProjection M.halfPlaneCover Q) (μ t).marking =ᵐ[
        volume.restrict LiZhongQC.upperHalf] rightCosetCoefficientSum (canonicalBandWidth s hs)
          (Γ.map (MulAut.conj Q).toMonoidHom) s t) ∧
      ∀ t, F (nativeFrickeHomeomorph hA hAlt (δ t)) =
        (lengths₀, Function.update angles₀ j
          (angles₀ j + (if b = 0 then 1 else -1) * (2 * Real.pi / (D.cuff j).length.toReal) * t)) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := nativeFrickeTopology hA
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  let θ := canonicalBandWidth s hs
  dsimp only
  obtain ⟨b, v, hb, hv, hv₀, hneg, μ, F, hMF⟩ :=
    OriginalFNRealization.exists_left_seam_actual_angular_markings D hp j A Q s hs hAΓ hcov hQA
  obtain ⟨Fs, hFs, N, E, u, F0, _hmark, hnclass, _hmap, _hcomponent,
      hK, _hcl, hproj, hlabel, _hclosed, _htrace, hlength, hfree⟩ :=
    OriginalFNRealization.exists_raw_angular_native_family R hg hgenus hA D j hp A Q s hs hAΓ hcov hQA
      μ F (fun t => (hMF t).1) (fun t => (hMF t).2.1)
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
  refine ⟨b, v, δ, μ, hb, hv, hv₀, hneg, hδ₀,
    fun t => hδclass t (μ t) (hMF t).2.2.2, fun t => (hMF t).2.2.2, ?_⟩
  exact originalFN_coordinates_of_target_pants_path R hg hgenus hA hAlt D
    φ Θ hφ hΘ j a δ hδ₀ n N E u hnδ hlength hphase

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
