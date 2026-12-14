module

public import LowDimensionalTopology.Geometry.Teichmuller.RegularAxisMarkedDistance
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMinimizingDoubleDisplacement

/-! Actual regular affine stretch gives hyperbolicity in the original marking. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC NativeMinimizers

/-- The regular-locus affine law on any positively marked smooth complex
structure forces the original full-QC modular class to be hyperbolic.
Quasiconformality and the behavior at quadratic zeros are conclusions of the proof. -/
theorem hyperbolic_of_regular_affine_stretch
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    (m : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
    (hm : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas m.toHomeomorph)
    (h : Y ≃ₜ Y) (Q : HolomorphicQuadraticDifferential S.toRiemannAtlas)
    (hQ : Q ≠ 0) {K : ℝ} (hK : 1 < K) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := S.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.isManifold
    let q := (Q : Y → ℂ → ℂ)
    let r := (K : ℂ) • q
    (∀ p, IsRegularPoint q p ↔ IsRegularPoint r (h p)) →
    (∀ p, IsRegularPoint q p →
      ∃ ζ η : ℂ → ℂ, IsNaturalParameterAt q p ζ ∧ IsNaturalParameterAt r (h p) η ∧
        ∀ᶠ z in 𝓝 (chartAt ℂ p p), η (localMapExpr h p z) = axisStretch K (ζ z)) →
    ∀ γ : SourceQCModular.Aut X,
      ContinuousMap.Homotopic
        (ContinuousMap.ofClass ((m.toHomeomorph.trans h).trans m.toHomeomorph.symm))
        (SourceQCModular.continuousMap γ) → IsHyperbolic R (SourceQCModular.mk γ) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isManifold
  let := S.t2Space
  let := S.connectedSpace
  let := S.compactSpace
  dsimp only
  intro hregular hcharts γ hhom
  let q : Y → ℂ → ℂ := Q
  have hqne : q ≠ 0 := fun heq => hQ (Subtype.ext heq)
  have hKpos : 0 < K := zero_lt_one.trans hK
  have hKne : (K : ℂ) ≠ 0 := by exact_mod_cast hKpos.ne'
  have hf : HasRegularAxisCharts h q ((K : ℂ) • q) K := ⟨hregular, hcharts⟩
  have hsq := hf.trans (hf.smul_positive hKpos)
  have hr : IsHolQuadDiff ((K : ℂ) • q) := (holQuadDiffSubmodule Y).smul_mem _ Q.property
  have hrne : (K : ℂ) • q ≠ 0 := smul_ne_zero hKne hqne
  have hs : IsHolQuadDiff ((K : ℂ) • ((K : ℂ) • q)) :=
    (holQuadDiffSubmodule Y).smul_mem _ hr
  have hsne : (K : ℂ) • ((K : ℂ) • q) ≠ 0 := smul_ne_zero hKne hrne
  let M : MarkedRiemannSurface R :=
    { carrier := Y
      topology := inferInstance
      surface := S
      marking := m
      orientation_preserving := hm }
  let m₀ := M.toSource
  let n := SourceReferenceChange.marked γ.val.symm (s28q_isQCRS_symm γ.property) m₀
  let o := SourceReferenceChange.marked γ.val.symm (s28q_isQCRS_symm γ.property) n
  have hcompatible : ContinuousMap.Homotopic
      ((m₀.marking.trans h : X ≃ₜ Y) : C(X, Y)) (ContinuousMap.ofClass (n.marking : X ≃ₜ Y)) := by
    have hh := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass m.toHomeomorph)).comp hhom
    have hleft : (ContinuousMap.ofClass m.toHomeomorph).comp
        (ContinuousMap.ofClass ((m.toHomeomorph.trans h).trans m.toHomeomorph.symm)) =
          ((m₀.marking.trans h : X ≃ₜ Y) : C(X, Y)) := by
      ext x
      exact m.toHomeomorph.apply_symm_apply (h (m.toHomeomorph x))
    have hright : (ContinuousMap.ofClass m.toHomeomorph).comp
        (SourceQCModular.continuousMap γ) = (ContinuousMap.ofClass (n.marking : X ≃ₜ Y)) := rfl
    rw [hleft, hright] at hh
    exact hh
  have hcompatible' : ContinuousMap.Homotopic
      ((n.marking.trans h : X ≃ₜ Y) : C(X, Y)) (ContinuousMap.ofClass (o.marking : X ≃ₜ Y)) :=
    SourceReferenceChange.marking_homotopy γ.val.symm (s28q_isQCRS_symm γ.property)
      (m := m₀) (n := n) (g := h) hcompatible
  have hsquarecompatible : ContinuousMap.Homotopic
      ((m₀.marking.trans (h.trans h) : X ≃ₜ Y) : C(X, Y))
      (ContinuousMap.ofClass (o.marking : X ≃ₜ Y)) := by
    have hh := (ContinuousMap.Homotopic.refl (h : C(Y, Y))).comp hcompatible
    have hh' : ContinuousMap.Homotopic
        ((m₀.marking.trans (h.trans h) : X ≃ₜ Y) : C(X, Y))
        ((n.marking.trans h : X ≃ₜ Y) : C(X, Y)) := by
      have he₁ : (h : C(Y, Y)).comp ((m₀.marking.trans h : X ≃ₜ Y) : C(X, Y)) =
          ((m₀.marking.trans (h.trans h) : X ≃ₜ Y) : C(X, Y)) := by
        ext x
        rfl
      have he₂ : (h : C(Y, Y)).comp (ContinuousMap.ofClass (n.marking : X ≃ₜ Y)) =
          ((n.marking.trans h : X ≃ₜ Y) : C(X, Y)) := by
        ext x
        rfl
      rw [he₁, he₂] at hh
      exact hh
    exact hh'.trans hcompatible'
  have hfirst := bookDistance_eq_abs_log_of_regular_axis hg (R.hasSourceGenus hR)
    m₀ n h Q.property hqne hr hrne hKpos hf hcompatible
  have hsecond := bookDistance_eq_abs_log_of_regular_axis hg (R.hasSourceGenus hR)
    m₀ o (h.trans h) Q.property hqne hs hsne (mul_pos hKpos hKpos) hsq hsquarecompatible
  let p : TeichSpace X := Quot.mk _ m₀
  let δ : SourceQCModular.ModularGroup X := (SourceQCModular.mk γ)⁻¹
  have hnclass : (Quot.mk _ n : TeichSpace X) = δ • p := rfl
  have hoclass : (Quot.mk _ o : TeichSpace X) = δ ^ 2 • p := by
    rw [pow_two, mul_smul]
    rfl
  have hfirst' : QCBookMetric.bookDistance p (δ • p) = |Real.log K| := by
    rw [← hnclass]
    exact hfirst
  have hsecond' : QCBookMetric.bookDistance p (δ ^ 2 • p) = |Real.log (K * K)| := by
    rw [← hoclass]
    exact hsecond
  have hlogpos : 0 < Real.log K := Real.log_pos hK
  have hpositive : 0 < displacement R δ p := by
    change 0 < QCBookMetric.bookDistance p (δ • p)
    rw [hfirst', abs_of_pos hlogpos]
    exact hlogpos
  have hdouble : QCBookMetric.bookDistance p (δ ^ 2 • p) =
      2 * QCBookMetric.bookDistance p (δ • p) := by
    rw [hsecond', hfirst', Real.log_mul hKpos.ne' hKpos.ne',
      abs_of_pos (add_pos hlogpos hlogpos), abs_of_pos hlogpos]
    ring
  have hpδ := isMinimizingPoint_of_displacement_square R hg hR δ p hpositive hdouble
  have hpγ : IsMinimizingPoint R (SourceQCModular.mk γ) p := by
    apply (isMinimizingPoint_iff R (SourceQCModular.mk γ) p).mpr
    intro z
    have hb := (isMinimizingPoint_iff R δ p).mp hpδ z
    change displacement R (SourceQCModular.mk γ)⁻¹ p ≤
      displacement R (SourceQCModular.mk γ)⁻¹ z at hb
    rwa [displacement_inv, displacement_inv] at hb
  refine ⟨?_, p, hpγ⟩
  rw [hpγ, ← displacement_inv R (SourceQCModular.mk γ) p]
  exact hpositive

end LowDimensionalTopology.Geometry.Teichmuller
