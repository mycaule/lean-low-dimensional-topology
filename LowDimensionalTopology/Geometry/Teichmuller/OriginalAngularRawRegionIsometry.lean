/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativeAtlas
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularSourceChartGerms
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularConvexLift
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPantsHalfStrip
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.RealSLGermCancellation

/-! Each genuine connected convex raw angular chart region has one
actual native real SL comparison. The map, lift, local germs and global
matrix are produced from the unchanged canonical raw QC marking. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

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
/-- An actual raw chart, in a specified real SL source coordinate, has
one native isometry on every genuine nonempty open convex region of its
proved domain. No lift or local-isometry conclusion is an input. -/
theorem originalCuff_raw_region_exists_native_realSL
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface)
    (b : Fin 2) (B : Deck) {U : Set ℍ} (hopen : IsOpen U) (hconv : HConvex U) (hne : U.Nonempty)
    (hdom : ∀ z ∈ U, B • z ∈ angularChartDomain
      (LiZhongQC.adjustProjection M.halfPlaneCover Q) s b) :
    ∃ C : Deck, ∀ z ∈ U, N.halfPlaneCover (C • z) =
      angularRawChartMap (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
        (canonicalBandWidth s hs) t b (B • z) := by
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  let T := angularRawInverseChart pQ m θ s t
  let f : ℍ → S.carrier := fun z => angularRawChartMap pQ m θ t b (B • z)
  have htop := (originalCuff_raw_chart_topology q hq hp A Q s hs hAΓ hcov hQA m t).1
  have hfc : Continuous f := (htop b).2.continuous.comp (continuous_const_smul B)
  obtain ⟨G, hGc, hG⟩ := exists_native_cover_lift_on_hConvex N hopen hconv hne f hfc.continuousOn
  have hn := originalCuff_raw_native_cover_realSL_germ q hq hp A Q s hs hAΓ hcov hQA
    S m F t hF hU N
  have hsource (x : ℍ) (hx : x ∈ U) : ∃ i, f x ∈ (T i).source ∧
      ∃ D : Deck, (fun z => T i (f z)) =ᶠ[𝓝 x] fun z : ℍ => D • z := by
    obtain ⟨i, hi, hlocal⟩ := angularRawInverseChart_germ_of_source_square pQ m θ s t htop
      f x b B (hdom x hx) Filter.EventuallyEq.rfl
    exact ⟨i, hi, B, hlocal⟩
  obtain ⟨C, hC⟩ := exists_realSL_eqOn_of_cover_chart_germs N.halfPlaneCover T f hopen
    hconv.isPreconnected hne G hGc hG hn hsource
  refine ⟨C, ?_⟩
  intro z hz
  have he : C • z = G z := hC hz
  rw [he]
  exact hG z hz

include hq hp hAΓ hcov hQA hF hU in
/-- The complete canonical strip has one actual native SL comparison
for the literal raw inverse elementary chart. -/
theorem originalCuff_raw_strip_exists_native_realSL
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) :
    ∃ C : Deck, ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      N.halfPlaneCover (C • z) = angularRawChartMap
        (LiZhongQC.adjustProjection M.halfPlaneCover Q) m (canonicalBandWidth s hs) t 1 z := by
  have hopen : IsOpen (hCanonicalRegion (hLogDilationSL s)) := by
    rw [hCanonicalRegion_logDilation]
    exact isOpen_lt ((continuous_const.mul UpperHalfPlane.continuous_re).abs) UpperHalfPlane.continuous_im
  have hne : (hCanonicalRegion (hLogDilationSL s)).Nonempty := by
    refine ⟨imaginaryAxisParam 0, ?_⟩
    rw [hCanonicalRegion_logDilation]
    change |Real.sinh s * (imaginaryAxisParam 0).re| < (imaginaryAxisParam 0).im
    simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re, mul_zero, abs_zero] using
      (imaginaryAxisParam 0).im_pos
  obtain ⟨C, hC⟩ := originalCuff_raw_region_exists_native_realSL q hq hp A Q s hs hAΓ hcov hQA
    S m F t hF hU N 1 1 hopen (canonical_log_strip_hConvex s hs) hne
      (fun z hz => by
        change (1 : Deck) • z ∈ hCanonicalRegion (hLogDilationSL s)
        simpa only [one_smul] using hz)
  refine ⟨C, ?_⟩
  intro z hz
  simpa only [one_smul] using hC z hz

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
