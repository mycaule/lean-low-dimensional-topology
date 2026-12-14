module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionCopyOrientation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPositiveClock
/-!
# Actual global-cuff BV phase when the given reflection exchanges copies

The original given involution produces its own intrinsic quotient action and
actual cuff permutation. For every exchanged intrinsic copy, its actual
ambient axis clock is positive, so every two ordered feet of the unchanged
original global cuff have exactly the same full BV phase after J. All input
clocks remain arbitrary. This is the copy-direction half of the full marked
squared-phase target; selected seam half-period matching remains separate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

theorem OriginalFNIntrinsicPants.exists_reflection_exchanged_copy_global_phases
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J) (hJC : J '' C = C)
    (hq : ∀ i, Function.Injective ((globalCuff i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hJcuffs : ∀ i, J '' range (globalCuff i).curve = range (globalCuff i).curve) :
    ∃ (F : D.Extension ≃ₜ D.Extension) (perm : Equiv.Perm (Fin 3)),
      (∀ x, D.projection (F x) = J (D.projection x)) ∧ Function.Involutive F ∧
      F '' D.kernel = D.kernel ∧
      (∀ i, F '' range (D.cuff i).curve = range (D.cuff (perm i)).curve) ∧
      ∀ i, perm i ≠ i → ∀ c₀ c₁ : range (globalCuff i).curve,
        originalCuffTwistPhase (globalCuff i) (hq i)
          (originalCuffReflectionFoot (globalCuff i) J (hJcuffs i) c₀)
          (originalCuffReflectionFoot (globalCuff i) J (hJcuffs i) c₁) =
        originalCuffTwistPhase (globalCuff i) (hq i) c₀ c₁ := by
  obtain ⟨_S, F, perm, _g, _hcanonical, _hS, _hg, hprojection, hinv, hK, _hcl,
      hcopies, _hcover, _hdist, hclocks⟩ :=
    D.exists_given_reflection_exchanged_copy_clocks J hJ hJC hJcuffs
  refine ⟨F, perm, hprojection, hinv, hK, hcopies, ?_⟩
  intro i hi c₀ c₁
  obtain ⟨L, k, n, _hk, hn, hcover, htrace, hnrange, c, hclock⟩ := hclocks i hi
  exact originalCuffTwistPhase_of_normalizer_translation (globalCuff i) (hq i) J (hJcuffs i)
    k n hn hcover (by rw [hnrange]; exact htrace) c hclock c₀ c₁
end LowDimensionalTopology.Geometry.Teichmuller
