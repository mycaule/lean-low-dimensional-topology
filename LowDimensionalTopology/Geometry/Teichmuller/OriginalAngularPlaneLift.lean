/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularStripUnfolding
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedNativeTarget

/-! The actual QC lift is rigid in every raw chart, in the same
covering plane in which its marked deck lengths are measured. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

open Filter

/-- Actual real SL comparisons on the entire translated open strip and
locally outside the compact support. -/
structure IsAngularPlaneLift {X : Type} (p : ℍ → X) (s : ℝ) (hs : 0 < s) (t : ℝ)
    (F : ℍ ≃ₜ ℍ) : Prop where
  strip : ∀ B : Deck, (∀ w : ℍ, p (B • w) = p w) →
    ∃ C : Deck, ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C • z = F (B • elementaryMap (canonicalBandWidth s hs) (-t) z)
  exterior : ∀ z : ℍ, p z ∉ p '' closedCanonicalSlopeBand s →
    ∃ C : Deck, (fun w : ℍ => C • w) =ᶠ[𝓝 z] F

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface}
variable (q : OriginalClosedGeodesic M)
variable (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
variable {Γ : Subgroup Deck}
variable (hp : let := R.toRiemannAtlas.toChartedSpace;
  LiZhongQC.IsUniformization Γ M.halfPlaneCover)
variable (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
variable (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
variable (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
variable (S : LiZhongQC.ClosedRS.{0}) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ) (t : ℝ)
variable (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
  (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
variable (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
  (Γ.map (MulAut.conj Q).toMonoidHom) F)
  (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))

include hq hp hAΓ hcov hQA hF hU in
set_option backward.isDefEq.respectTransparency false in
/-- Rigidity is obtained by comparing the two atlases at each actual lift,
without replacing the developing map with a different uniformization. -/
theorem originalCuff_isAngularPlaneLift :
    IsAngularPlaneLift (LiZhongQC.adjustProjection M.halfPlaneCover Q) s hs t F := by
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  let T := angularRawInverseChart pQ m θ s t
  obtain ⟨N, hN⟩ := exists_hyperbolicSurfaceModel_of_uniformization
    S.toNative.toRiemannSurface (NormalizedCoefficientTransport.source_uniformization_toNative S hU)
  have htop := (originalCuff_raw_chart_topology q hq hp A Q s hs hAΓ hcov hQA m t).1
  have hn := originalCuff_raw_native_cover_realSL_germ q hq hp A Q s hs hAΓ hcov hQA
    S m F t hF hU N
  have hg (B : Deck) (hB : ∀ w : ℍ, pQ (B • w) = pQ w) (b : Fin 2)
      (x : ℍ) (hx : x ∈ angularChartDomain pQ s b) :
      ∃ C : Deck, (fun w : ℍ => C • w) =ᶠ[𝓝 x]
        fun w => F (B • angularChartParameter θ t b w) := by
    let f := angularRawChartMap pQ m θ t b
    let G := fun w => F (B • angularChartParameter θ t b w)
    have hc : Continuous G := F.continuous.comp
      ((continuous_const_smul B).comp (angularChartParameter θ t b).continuous)
    have he (z : ℍ) (_ : z ∈ univ) : N.halfPlaneCover (G z) = f z := by
      rw [hN]
      change m (pQ (F.symm (F (B • angularChartParameter θ t b z)))) = _
      rw [F.symm_apply_apply, hB]
      rfl
    refine realSL_germ_of_cover_chart_germs N.halfPlaneCover T f isOpen_univ G
      hc.continuousOn he hn (mem_univ x) ?_
    obtain ⟨i, hi, hi'⟩ := angularRawInverseChart_germ_of_source_square
      pQ m θ s t htop f x b 1 (by simpa only [one_smul] using hx)
        (by simp only [one_smul]; exact EventuallyEq.rfl)
    exact ⟨i, hi, 1, hi'⟩
  constructor
  · intro B hB
    let U := hCanonicalRegion (hLogDilationSL s)
    have hne : U.Nonempty := by
      refine ⟨imaginaryAxisParam 0, ?_⟩
      unfold U
      rw [hCanonicalRegion_logDilation]
      change |Real.sinh s * (imaginaryAxisParam 0).re| < (imaginaryAxisParam 0).im
      simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re, mul_zero, abs_zero]
        using (imaginaryAxisParam 0).im_pos
    obtain ⟨C, hC⟩ := exists_realSL_eqOn_of_germs (canonical_log_strip_hConvex s hs).isPreconnected
      hne _ (hg B hB 1)
    exact ⟨C, fun z hz => hC hz⟩
  · intro z hz
    obtain ⟨C, hC⟩ := hg 1 (fun w => by rw [one_smul]) 0 z hz
    simp only [one_smul] at hC
    exact ⟨C, hC⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
