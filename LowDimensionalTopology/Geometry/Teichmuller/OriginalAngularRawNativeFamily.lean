/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawNativeRealization
public import LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalGlobalFricke

/-! Choose the complete actual native FN geometry for ALL real times of
the given raw angular family. Every target model is constructed on the
unchanged raw target carrier and atlas. The source-marked class, actual
raw transport map, full cuff traces and BV lengths, and whole intrinsic
transport are retained uniformly. No final phase or class identity is an
input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Surfaces.HandlePresentation Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The actual all-time raw family produces its entire same-target native
marked FN family. Canonical availability chooses models internally, while
every actual raw marking remains the corresponding transport map. -/
theorem OriginalFNRealization.exists_raw_angular_native_family
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let := R.toRiemannAtlas.toChartedSpace
    ∀ (μ : ℝ → LiZhongQC.MarkedRS X) (F : ℝ → (ℍ ≃ₜ ℍ))
      (_hF : ∀ t z, (F t z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
        (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
      (_hU : ∀ t, LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
        (Γ.map (MulAut.conj Q).toMonoidHom) (F t))
        (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) (μ t).marking (F t))),
      ∃ (Fs : ∀ t, SmoothSurfaceEquiv R.toRiemannSurface (μ t).X.toNative.toRiemannSurface)
        (hFs : ∀ t, PreservesComplexOrientation R.toRiemannAtlas
          (μ t).X.toNative.toRiemannAtlas (Fs t).toHomeomorph)
        (N : ∀ t, HyperbolicSurfaceModel (μ t).X.toNative.toRiemannSurface),
        let n := fun t => MarkedRiemannSurface.ofSourceRepresentative (R := R) (μ t) (Fs t) (hFs t)
        ∃ (E : ∀ t, OriginalFNRealization (N t) inc)
          (u : ∀ t, OriginalFNMarkedTransport D (n t) (E t))
          (F0 : ∀ t a, (D.pants a).Extension ≃ₜ ((E t).pants a).Extension),
          (∀ t, ContinuousMap.Homotopic (ContinuousMap.ofClass (μ t).marking) (n t).markingMap) ∧
          (∀ t, Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (n t).toSource =
            Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (μ t)) ∧
          (∀ t, (u t).map = (μ t).marking) ∧
          (∀ t a, ((E t).component a).val = (μ t).marking '' (D.component a).val) ∧
          (∀ t a, F0 t a '' (D.pants a).kernel = ((E t).pants a).kernel) ∧
          (∀ t a, F0 t a '' closure (D.pants a).kernel = closure ((E t).pants a).kernel) ∧
          (∀ t a x, ((E t).pants a).projection (F0 t a x) =
            (μ t).marking ((D.pants a).projection x)) ∧
          (∀ t a i, F0 t a '' range ((D.pants a).cuff i).curve =
            range (((E t).pants a).cuff i).curve) ∧
          (∀ t a x, ((u t).closureMap a x).val = F0 t a x.val) ∧
          (∀ t k, (μ t).marking '' range (D.cuff k).curve = range ((E t).cuff k).curve) ∧
          (∀ t k, ((E t).cuff k).length = (D.cuff k).length) ∧
          ∀ t k, LiZhongQC.FreelyHomotopic
            ⟨(μ t).marking (D.cuff k).toLoop.1, (D.cuff k).toLoop.2.map (μ t).marking.continuous⟩
            ((E t).cuff k).toLoop := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  dsimp only
  intro μ F hF hU
  choose Fs0 hFs0 _hhom0 _hclass0 using fun t : ℝ => exists_same_target_native_marking R hg hgenus (μ t)
  let n0 := fun t => MarkedRiemannSurface.ofSourceRepresentative (R := R) (μ t) (Fs0 t) (hFs0 t)
  let N : ∀ t, HyperbolicSurfaceModel (μ t).X.toNative.toRiemannSurface :=
    fun t => (chosenCanonicalModel hA (n0 t)).model
  have hex (t : ℝ) := OriginalFNRealization.exists_raw_angular_native_realization
    R hg hgenus D j hp A Q s hs hAΓ hcov hQA (μ t) (F t) t (hF t) (hU t) (N t)
  choose Fs hFs hmark hclass E u F0 hmap hcomponent hK hcl hproj hlabel hclosed htrace hlength hfree using hex
  exact ⟨Fs, hFs, N, E, u, F0, hmark, hclass, hmap, hcomponent, hK, hcl,
    hproj, hlabel, hclosed, htrace, hlength, hfree⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
