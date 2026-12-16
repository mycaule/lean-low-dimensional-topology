module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDirectionalDehnPowers

/-! Signed real angular control transfers to positive natural powers of an
arbitrary actual annulus, preserving each of the two free classes. -/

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
/-- A uniform signed angular lower bound transfers to both actual annular
twist directions, with the same original full periods. -/
theorem OriginalClosedGeodesic.weakened_mul_length_le_each_dehn_pow_of_crossing_control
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
    (hcontrol : ∀ (t : ℝ), t ≠ 0 → ∀ (F : ℍ ≃ₜ ℍ),
      IsAngularPlaneLift (LiZhongQC.adjustProjection M.halfPlaneCover Q) s hs t F →
      ∀ (E : Deck), (∀ z : ℍ, F (D.deck • z) = E • F z) →
      4 < (Matrix.trace E.val) ^ 2 →
      |t| ≤ 2 * (2 * s) + 2 * r.length.toReal + 2 * LiZhongQC.translationLength E)
    (B₀ : Circle × I → X) (he₀ : Topology.IsClosedEmbedding B₀)
    (ho₀ : IsOpen (B₀ '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => B₀ (z, a)) = range q.curve) {k : ℕ} (hk : 0 < k) :
    let T := (dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k
    ((k : ℝ) / 2 - 1) * q.length.toReal ≤ r.length.toReal + mappedLoopFreeLength M r.toLoop T ∧
      ((k : ℝ) / 2 - 1) * q.length.toReal ≤ r.length.toReal + mappedLoopFreeLength M r.toLoop T.symm := by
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
  have hlength (t : ℝ) (ht : t ≠ 0) (H : X ≃ₜ X)
      (hcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
        H (p z) = p (elementaryMap (canonicalBandWidth s hs) (-t) z))
      (hoff : ∀ x, x ∉ p '' closedCanonicalSlopeBand s → H x = x) :
      |t| ≤ 2 * (2 * s) + 2 * r.length.toReal + 2 * mappedLoopFreeLength M r.toLoop H.symm := by
    obtain ⟨F, E, hF, hE, htE, hlen⟩ := exists_actual_angular_corrected_period R q hq hp
      A Q s hs hAΓ hcov hQA D t H hcollar hoff
    have h := hcontrol t ht F hF E hE htE
    rwa [hlen] at h
  have hpos := hlength u hu.ne' Ck hCkcollar hCkoff
  have hneg := hlength (-u) (neg_ne_zero.mpr hu.ne') Ck.symm hCkinv hCkinvoff
  rw [abs_of_pos hu] at hpos
  rw [abs_neg, abs_of_pos hu, Homeomorph.symm_symm] at hneg
  have hqLen := originalCuff_full_length_eq_twice_log_parameter q hp A Q s hs hAΓ hcov hQA
  change (k : ℝ) * (2 * s) ≤ _ at hpos hneg
  rw [← hqLen] at hpos hneg
  have hpos' : ((k : ℝ) / 2 - 1) * q.length.toReal ≤
      r.length.toReal + mappedLoopFreeLength M r.toLoop Ck.symm := by nlinarith [hpos]
  have hneg' : ((k : ℝ) / 2 - 1) * q.length.toReal ≤
      r.length.toReal + mappedLoopFreeLength M r.toLoop Ck := by nlinarith [hneg]
  have hBcore : range (fun z => B (z, angularCoreHeight)) = range q.curve :=
    (full_period_annulus_core p s hs B hB).trans htrace.symm
  have hcompare := dehnAmbientHomeomorph_homotopic_or_symm_of_core_trace_eq
    B₀ B he₀ he ho₀ ho a angularCoreHeight ha (by constructor <;> norm_num [angularCoreHeight])
    (hcore.trans hBcore.symm)
  dsimp only
  rcases hcompare with h | h
  · have hh := homotopic_homeomorph_pow h k
    have hv := mappedLoopFreeLength_eq_of_homotopic M r.toLoop hh
    have hi := mappedLoopFreeLength_eq_of_homotopic M r.toLoop (homotopic_homeomorph_symm hh)
    exact ⟨by rw [hv]; exact hneg', by rw [hi]; exact hpos'⟩
  · have hh := homotopic_homeomorph_pow h k
    change ContinuousMap.Homotopic
      (ContinuousMap.ofClass ((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k))
      (ContinuousMap.ofClass ((C⁻¹) ^ k)) at hh
    rw [inv_pow] at hh
    have hv := mappedLoopFreeLength_eq_of_homotopic M r.toLoop hh
    have hi := mappedLoopFreeLength_eq_of_homotopic M r.toLoop (homotopic_homeomorph_symm hh)
    change mappedLoopFreeLength M r.toLoop (dehnAmbientHomeomorph B₀ he₀ ho₀ ^ k).symm =
      mappedLoopFreeLength M r.toLoop Ck at hi
    exact ⟨by rw [hv]; exact hpos', by rw [hi]; exact hneg'⟩

end LowDimensionalTopology.Geometry.Surfaces
