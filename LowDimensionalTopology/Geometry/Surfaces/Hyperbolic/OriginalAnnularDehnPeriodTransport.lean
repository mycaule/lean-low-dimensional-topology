module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeneralDehnLengthControl

/-! The actual positive and negative angular full periods realize the two
fixed original annular twist classes. Quantitative estimates can be applied
without selecting an orientation of the annular core. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LowDimensionalTopology.Geometry.Fuchsian Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Both fixed original twist classes are represented by the two opposite
actual angular deformations, with only their order left unspecified. -/
theorem OriginalClosedGeodesic.exists_signed_angular_periods_of_dehn_pow
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    {N : ℕ} (D : NativeOnCutCrossingPeriodData (LiZhongQC.adjustProjection M.halfPlaneCover Q)
      (LiZhongQC.conjGroup Γ Q) (range q.curve) r.toLoop r.length.toReal N)
    (B₀ : Circle × I → X) (he₀ : Topology.IsClosedEmbedding B₀)
    (ho₀ : IsOpen (B₀ '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => B₀ (z, a)) = range q.curve) {k : ℕ} (hk : 0 < k) :
    let T := (dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k
    let u := (k : ℝ) * (2 * s)
    ∃ (FPos FNeg : ℍ ≃ₜ ℍ) (EPos ENeg : Deck),
      IsAngularPlaneLift (LiZhongQC.adjustProjection M.halfPlaneCover Q) s hs u FPos ∧
      (∀ z : ℍ, FPos (D.deck • z) = EPos • FPos z) ∧ 4 < (Matrix.trace EPos.val) ^ 2 ∧
      IsAngularPlaneLift (LiZhongQC.adjustProjection M.halfPlaneCover Q) s hs (-u) FNeg ∧
      (∀ z : ℍ, FNeg (D.deck • z) = ENeg • FNeg z) ∧ 4 < (Matrix.trace ENeg.val) ^ 2 ∧
      ((mappedLoopFreeLength M r.toLoop T = LiZhongQC.translationLength EPos ∧
          mappedLoopFreeLength M r.toLoop T.symm = LiZhongQC.translationLength ENeg) ∨
        (mappedLoopFreeLength M r.toLoop T = LiZhongQC.translationLength ENeg ∧
          mappedLoopFreeLength M r.toLoop T.symm = LiZhongQC.translationLength EPos)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  have hfib := originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA
  have htrace := originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA
  obtain ⟨B, he, ho, hB⟩ := exists_full_period_annulus p s hs hpQ.1.continuous
    hpQ.1.isLocalHomeomorph.isOpenMap hfib
  let C := dehnAmbientHomeomorph B he ho
  let Ck := C ^ k
  let u : ℝ := (k : ℝ) * (2 * s)
  have hu : 0 < u := mul_pos (Nat.cast_pos.mpr hk) (by positivity)
  have hCcollar := full_period_annulus_collar p s hs B he ho hB hfib
  have hCoff := full_period_annulus_off p s hs B he ho hB
  have hCkcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      Ck (p z) = p (elementaryMap (canonicalBandWidth s hs) (-u) z) :=
    angular_correction_pow_collar p (canonicalBandWidth s hs) s (2 * s) C hCcollar k
  have hCkoff (x : X) (hx : x ∉ p '' closedCanonicalSlopeBand s) : Ck x = x :=
    homeomorph_pow_apply_of_fixed C (hCoff x hx) k
  have hCkinv : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      Ck.symm (p z) = p (elementaryMap (canonicalBandWidth s hs) (-(-u)) z) := by
    simpa only [neg_neg] using
      angular_correction_inverse_collar p (canonicalBandWidth s hs) s u Ck hCkcollar
  have hCkinvoff := angular_correction_inverse_off Ck (p '' closedCanonicalSlopeBand s) hCkoff
  obtain ⟨FPos, EPos, hFPos, hEPos, htEPos, hlenPos⟩ := exists_actual_angular_corrected_period R q hq hp
    A Q s hs hAΓ hcov hQA D u Ck hCkcollar hCkoff
  obtain ⟨FNeg, ENeg, hFNeg, hENeg, htENeg, hlenNeg⟩ := exists_actual_angular_corrected_period R q hq hp
    A Q s hs hAΓ hcov hQA D (-u) Ck.symm hCkinv hCkinvoff
  change LiZhongQC.translationLength EPos = mappedLoopFreeLength M r.toLoop Ck.symm at hlenPos
  change LiZhongQC.translationLength ENeg = mappedLoopFreeLength M r.toLoop Ck at hlenNeg
  have hBcore : range (fun z => B (z, angularCoreHeight)) = range q.curve :=
    (full_period_annulus_core p s hs B hB).trans htrace.symm
  have hcompare := dehnAmbientHomeomorph_homotopic_or_symm_of_core_trace_eq
    B₀ B he₀ he ho₀ ho a angularCoreHeight ha (by constructor <;> norm_num [angularCoreHeight])
    (hcore.trans hBcore.symm)
  refine ⟨FPos, FNeg, EPos, ENeg, hFPos, hEPos, htEPos, hFNeg, hENeg, htENeg, ?_⟩
  rcases hcompare with h | h
  · have hh := homotopic_homeomorph_pow h k
    have hv := mappedLoopFreeLength_eq_of_homotopic M r.toLoop hh
    have hi := mappedLoopFreeLength_eq_of_homotopic M r.toLoop (homotopic_homeomorph_symm hh)
    exact Or.inr ⟨hv.trans hlenNeg.symm, hi.trans hlenPos.symm⟩
  · have hh := homotopic_homeomorph_pow h k
    change ContinuousMap.Homotopic
      (ContinuousMap.ofClass ((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k))
      (ContinuousMap.ofClass ((C⁻¹) ^ k)) at hh
    rw [inv_pow] at hh
    have hv := mappedLoopFreeLength_eq_of_homotopic M r.toLoop hh
    have hi := mappedLoopFreeLength_eq_of_homotopic M r.toLoop (homotopic_homeomorph_symm hh)
    change mappedLoopFreeLength M r.toLoop (dehnAmbientHomeomorph B₀ he₀ ho₀ ^ k).symm =
      mappedLoopFreeLength M r.toLoop Ck at hi
    exact Or.inl ⟨hv.trans hlenPos.symm, hi.trans hlenNeg.symm⟩

end LowDimensionalTopology.Geometry.Surfaces
