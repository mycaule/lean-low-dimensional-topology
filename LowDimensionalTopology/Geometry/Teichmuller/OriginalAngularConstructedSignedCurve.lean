/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularConstructedCoordinatePath

/-! The constructed actual angular path has a complete real angle
parameter after an explicit affine change of variable. This supplies the
full signed FN curve, its reference point, actual negative seam germ and
raw QC markings, using neither global coordinate injectivity nor marked
rigidity or gluing realization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped unitInterval UpperHalfPlane Topology
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Surfaces.HandlePresentation
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
variable (D₀ : OriginalFNRealization M inc)

/-- Construct the entire real-angle curve and its SAME raw signed
markings directly from actual angular deformation. Its reference point
and exact coordinates are retained without any global FN inverse input. -/
theorem exists_originalSignedAngularTwistConstructedCurve
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (j : Fin (3 * g - 3)) (A Q : Deck) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D₀.cuff j).toLoop)
    (hQA : Hyperbolic.realSLMobius (Q * A * Q⁻¹) =
      Hyperbolic.realSLMobius (Fuchsian.hLogDilationSL s)) :
    let := R.toRiemannAtlas.toChartedSpace
    let := nativeFrickeTopology hA
    let q := D₀.cuff j
    let L := q.length.toReal
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
    let θ := canonicalBandWidth s hs
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
    let lengths₀ := (F x₀).1
    let angles₀ := (F x₀).2
    ∃ γ : C(ℝ, TeichmullerSpace.{0, 0} R),
      (∀ ξ : ℝ,
        F (nativeFrickeHomeomorph hA hAlt (γ ξ)) =
          (lengths₀, Function.update angles₀ j ξ)) ∧
      γ (angles₀ j) = TeichmullerSpace.basePoint R ∧
      ∃ (b : Fin 2) (v : C(I, ℍ)),
        (∀ u : I, pQ (v u) =
          (D₀.pants (inc.copy (j, b)).1).projection ((D₀.seam (j, b)).curve u)) ∧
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
              rightCosetCoefficientSum θ ΓQ s t := by
  let := R.toRiemannAtlas.toChartedSpace
  let := nativeFrickeTopology hA
  let C := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
  let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
  let angles₀ := (C x₀).2
  dsimp only
  obtain ⟨b, v, δ, μ, _hb, hv, hv₀, hneg, hδ₀, hclass, hcoeff, hcoord⟩ :=
    OriginalFNRealization.exists_constructed_angular_coordinate_path R hg hgenus hA hAlt D₀
      φ Θ hφ hΘ hp j A Q s hs hAΓ hcov hQA
  let a : ℝ := (if b = 0 then 1 else -1) * (2 * Real.pi / (D₀.cuff j).length.toReal)
  have hpositive : 0 < 2 * Real.pi / (D₀.cuff j).length.toReal :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (D₀.cuff j).length_toReal_pos
  have ha : a ≠ 0 := mul_ne_zero (by split_ifs <;> norm_num) hpositive.ne'
  let γ : C(ℝ, TeichmullerSpace.{0, 0} R) :=
    ⟨fun ξ => δ ((ξ - angles₀ j) / a),
      δ.continuous.comp ((continuous_id.sub continuous_const).div_const a)⟩
  have hγ (ξ : ℝ) : C (nativeFrickeHomeomorph hA hAlt (γ ξ)) =
      ((C x₀).1, Function.update angles₀ j ξ) := by
    have hh := hcoord ((ξ - angles₀ j) / a)
    change C (nativeFrickeHomeomorph hA hAlt (δ ((ξ - angles₀ j) / a))) =
      ((C x₀).1, Function.update angles₀ j (angles₀ j + a * ((ξ - angles₀ j) / a))) at hh
    have he : angles₀ j + a * ((ξ - angles₀ j) / a) = ξ := by
      field_simp
      ring
    rw [he] at hh
    exact hh
  have hγ₀ : γ (angles₀ j) = TeichmullerSpace.basePoint R := by
    change δ ((angles₀ j - angles₀ j) / a) = _
    simpa only [sub_self, zero_div] using hδ₀
  refine ⟨γ, hγ, hγ₀, b, v, hv, hv₀, hneg, μ, ?_, hcoeff⟩
  intro t
  have he : γ (angles₀ j + a * t) = δ t := by
    change δ (((angles₀ j + a * t) - angles₀ j) / a) = δ t
    congr 1
    field_simp
    ring
  exact (hclass t).trans (congrArg (TeichmullerSpace.toSource R) he.symm)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
