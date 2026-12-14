module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AngularCorrectionSmoothMarking
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AngularCorrectionPowers
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicClosedAnnulus
public import LowDimensionalTopology.Geometry.Surfaces.Topology.DehnAmbientCoreTraceHomotopy

/-! Actual original annular twist powers admit positive smooth representatives
in their unchanged homotopy classes. The proof retains the actual angular
correction, its analytic target comparison, and the original smooth surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- A genuine angular correction has a positive smooth inverse representative
on the same original closed surface, without specifying a second curve. -/
theorem exists_positive_smooth_inverse_of_angular_correction
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (t : ℝ) (C : X ≃ₜ X)
    (hcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q
          (elementaryMap (canonicalBandWidth s hs) (-t) z))
    (hoff : ∀ x, x ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s →
      C x = x) :
    ∃ f : OrientedSurfaceAut R,
      ContinuousMap.Homotopic (ContinuousMap.ofClass f.toHomeomorph) (ContinuousMap.ofClass C.symm) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let ΓQ := LiZhongQC.conjGroup Γ Q
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ := LiZhongQC.adjustProjection_isUniformization hp Q
  let : Countable ΓQ := (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hpQ)).to_subtype
  have hsep := originalCuff_angular_one_support_of_covers q hq hp A Q s hs hAΓ hcov hQA
  obtain ⟨μ, F, hMF⟩ := exists_actual_angular_marked_family R hpQ (canonicalBandWidth s hs) s hsep
  obtain ⟨Fs, hFs, hhom, _hsame⟩ := exists_same_target_native_marking R hg hR (μ t)
  let e := C.trans (μ t).marking
  have ha := originalCuff_angular_correction_analytic q hq hp A Q s hs hAΓ hcov hQA
    t (μ t).X (μ t).marking (F t) (hMF t).1 (hMF t).2.1 C hcollar hoff
  have he := riemannAnalyticMap_homeomorph_symm e ha
  let f := Fs.trans (SmoothSurfaceEquiv.ofConformalHomeomorph
    (μ t).X.toNative.toRiemannSurface R.toRiemannSurface e.symm he)
  have hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph :=
    (analyticHomeomorph_preservesComplexOrientation e.symm he).comp hFs Fs.toHomeomorph.continuous
  refine ⟨⟨f, hf⟩, ?_⟩
  have hc := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass e.symm)).comp hhom.symm
  have hcancel : (ContinuousMap.ofClass e.symm).comp (ContinuousMap.ofClass (μ t).marking) =
      ContinuousMap.ofClass C.symm := by
    ext x
    exact congrArg C.symm ((μ t).marking.symm_apply_apply x)
  rw [hcancel] at hc
  exact hc

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Teichmuller Teichmuller.AngularTwist

set_option backward.isDefEq.respectTransparency false in
/-- Every power of an actual annular twist around an original simple
geodesic is represented by an actual positive smooth automorphism. -/
theorem OriginalClosedGeodesic.exists_oriented_smooth_dehn_pow
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (B₀ : Circle × I → X) (he₀ : Topology.IsClosedEmbedding B₀)
    (ho₀ : IsOpen (B₀ '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => B₀ (z, a)) = range q.curve) (k : ℕ) :
    ∃ f : OrientedSurfaceAut R,
      ContinuousMap.Homotopic (ContinuousMap.ofClass ((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k))
        (ContinuousMap.ofClass f.toHomeomorph) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  have hfib := originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA
  have htrace := originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA
  obtain ⟨B, he, ho, hB⟩ := exists_full_period_annulus p s hs hpQ.1.continuous
    hpQ.1.isLocalHomeomorph.isOpenMap hfib
  let C := dehnAmbientHomeomorph B he ho
  have hCcollar := full_period_annulus_collar p s hs B he ho hB hfib
  have hCoff := full_period_annulus_off p s hs B he ho hB
  have hBcore : range (fun z => B (z, angularCoreHeight)) = range q.curve :=
    (full_period_annulus_core p s hs B hB).trans htrace.symm
  have hcompare := dehnAmbientHomeomorph_homotopic_or_symm_of_core_trace_eq
    B₀ B he₀ he ho₀ ho a angularCoreHeight ha (by constructor <;> norm_num [angularCoreHeight])
    (hcore.trans hBcore.symm)
  have hCkcollar := angular_correction_pow_collar p (canonicalBandWidth s hs) s (2 * s) C hCcollar k
  have hCkoff (x : X) (hx : x ∉ p '' closedCanonicalSlopeBand s) : (C ^ k) x = x :=
    homeomorph_pow_apply_of_fixed C (hCoff x hx) k
  obtain ⟨f, hf⟩ := exists_positive_smooth_inverse_of_angular_correction R (Nat.lt_of_succ_le hg) hR
    q hq hp A Q s hs hAΓ hcov hQA ((k : ℝ) * (2 * s)) (C ^ k) hCkcollar hCkoff
  rcases hcompare with h | h
  · refine ⟨f⁻¹, (homotopic_homeomorph_pow h k).trans ?_⟩
    simpa only [OrientedSurfaceAut.toHomeomorph_inv, Homeomorph.symm_symm] using
      (homotopic_homeomorph_symm hf).symm
  · refine ⟨f, ?_⟩
    have hh := homotopic_homeomorph_pow h k
    change ContinuousMap.Homotopic
      (ContinuousMap.ofClass ((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k))
      (ContinuousMap.ofClass ((C⁻¹) ^ k)) at hh
    rw [inv_pow] at hh
    exact hh.trans hf.symm

end LowDimensionalTopology.Geometry.Surfaces
