/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalEndpointFrame

/-! A complete actual canonical model for every prescribed ordered polygon
exists with its last alpha attracting point equal to either one or minus
one. Its sign is produced by the original endpoint frame. Every label, the
actual target, the basepoint and all endpoint deck maps are retained.
This is a separate result; it does not weaken positive normalized-model
availability or declare that proposition true for arbitrary bare markings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius Fuchsian

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}

/-- The complete original ordered model with its actual endpoint sign.
All fields except the explicitly retained sign have the same geometric
meaning as the original positive normalized model. -/
structure SignedCanonicalFuchsianModel (hg : 1 < g)
    (e : X ≃ₜ PolygonQuotient g) (m : MarkedRiemannSurface.{0, 0} R) where
  model : HyperbolicSurfaceModel m.surface.toRiemannSurface
  liftBase : ℍ
  liftBase_proj : model.halfPlaneCover liftBase =
    (m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val
  matrices : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ
  represents : ∀ (d : Edge g) (z : ℍ), matrices d • z =
    model.markedPolygonEndpointDeck (m.marking.toHomeomorph.symm.trans e)
      liftBase liftBase_proj d • z
  sign : ℝ
  sign_eq : sign = 1 ∨ sign = -1
  alpha_attracting : MobiusAttractiveFixedPoint
    (realSLMobius (matrices (finalHandle hg, 0))) ((sign : ℂ) : ExtendedComplex)
  beta_attracting_repelling : IsMobiusAttractingRepellingPair
    (realSLMobius (matrices (finalHandle hg, 1))) ∞ (0 : ℂ)

/-- Any actual endpoint frame yields the full signed model by a positive
dilation. The entire cover and every matrix change through one same SL map. -/
theorem exists_signedCanonicalModel_of_endpointFrame
    (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g) (m : MarkedRiemannSurface.{0, 0} R)
    (F : OriginalCanonicalEndpointFrame m.surface hg (m.marking.toHomeomorph.symm.trans e)) :
    ∃ P : SignedCanonicalFuchsianModel hg e m,
      P.sign = F.coordinate / |F.coordinate| ∧
      ∃ U : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        P.liftBase = U • F.liftBase ∧
        (∀ z : ℍ, P.model.halfPlaneCover z = F.model.halfPlaneCover (U⁻¹ • z)) ∧
        P.matrices = fun d => U * F.matrices d * U⁻¹ := by
  let x := F.coordinate
  let ε := x / |x|
  have hx : x ≠ 0 := F.coordinate_ne_zero
  have habs : 0 < |x| := abs_pos.mpr hx
  have heps : ε = 1 ∨ ε = -1 := by
    rcases lt_or_gt_of_ne hx with hn | hp
    · right
      dsimp only [ε]
      rw [abs_of_neg hn]
      field_simp
    · left
      dsimp only [ε]
      rw [abs_of_pos hp, div_self hx]
  let D := verticalDilationSL (1 / |x|) (one_div_pos.mpr habs)
  let U := D * F.frame
  have hD := realSLMobius_verticalDilation (1 / |x|) (one_div_pos.mpr habs)
  have hUa : (realSLMobius U).val F.alphaAttract = ((ε : ℂ) : ExtendedComplex) := by
    rw [show U = D * F.frame from rfl, map_mul]
    change (realSLMobius D).val ((realSLMobius F.frame).val F.alphaAttract) = _
    rw [F.frame_alpha_attract, hD, mobiusScaling_coe]
    apply congrArg (fun w : ℂ => (w : ExtendedComplex))
    change (((1 / |x| : ℝ) : ℂ) * (x : ℂ)) = (ε : ℂ)
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    dsimp only [ε]
    ring
  have hUr : (realSLMobius U).val F.betaRepel = (0 : ℂ) := by
    rw [show U = D * F.frame from rfl, map_mul]
    change (realSLMobius D).val ((realSLMobius F.frame).val F.betaRepel) = _
    rw [F.frame_beta_repel, hD, mobiusScaling_coe]
    simp
  have hUb : (realSLMobius U).val F.betaAttract = ∞ := by
    rw [show U = D * F.frame from rfl, map_mul]
    change (realSLMobius D).val ((realSLMobius F.frame).val F.betaAttract) = _
    rw [F.frame_beta_attract, hD, mobiusScaling_infty]
  obtain ⟨N, hcover, hb, hrep⟩ := m.exists_adjusted_markedPolygon_model F.model e
    F.liftBase F.liftBase_proj F.matrices F.represents U
  have hα : MobiusAttractiveFixedPoint
      (realSLMobius (U * F.matrices (finalHandle hg, 0) * U⁻¹))
      ((ε : ℂ) : ExtendedComplex) := by
    obtain ⟨r, hr⟩ := F.alpha_attracting
    have hh := hr.conjugation (realSLMobius U)
    rw [hUa] at hh
    exact ⟨(realSLMobius U).val r, by simpa only [map_mul, map_inv] using hh⟩
  have hβ : IsMobiusAttractingRepellingPair
      (realSLMobius (U * F.matrices (finalHandle hg, 1) * U⁻¹)) ∞ (0 : ℂ) := by
    have hh := F.beta_attracting_repelling.conjugation (realSLMobius U)
    rw [hUb, hUr] at hh
    simpa only [map_mul, map_inv] using hh
  exact ⟨{
    model := N
    liftBase := U • F.liftBase
    liftBase_proj := hb
    matrices := fun d => U * F.matrices d * U⁻¹
    represents := hrep
    sign := ε
    sign_eq := heps
    alpha_attracting := hα
    beta_attracting_repelling := hβ }, rfl, U, rfl, hcover, rfl⟩

/-- Every original marked target has a complete actual signed canonical
model for the unchanged prescribed polygon, with no availability premise. -/
theorem nonempty_signedCanonicalFuchsianModel
    (R : ClosedRiemannSurface X) (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (m : MarkedRiemannSurface.{0, 0} R) : Nonempty (SignedCanonicalFuchsianModel hg e m) := by
  obtain ⟨F⟩ := nonempty_originalCanonicalEndpointFrame m.surface hg
    (m.marking.toHomeomorph.symm.trans e)
  obtain ⟨P, _hsign, _hU⟩ := exists_signedCanonicalModel_of_endpointFrame hg e m F
  exact ⟨P⟩

namespace SignedCanonicalFuchsianModel
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

/-- A positive signed model is exactly an actual model of the original
positive contract, keeping the same cover, base and every ordered matrix. -/
def toNormalized (P : SignedCanonicalFuchsianModel hg e m) (hp : P.sign = 1) :
    NormalizedCanonicalFuchsianModel hg e m where
  model := P.model
  liftBase := P.liftBase
  liftBase_proj := P.liftBase_proj
  matrices := P.matrices
  represents := P.represents
  alpha_attracting := by simpa only [hp, Complex.ofReal_one] using P.alpha_attracting
  beta_attracting_repelling := P.beta_attracting_repelling

/-- The sign of any complete signed model detects the original positive
model's existence, even if a different covering model is proposed. -/
theorem normalized_nonempty_iff_positive (P : SignedCanonicalFuchsianModel hg e m) :
    Nonempty (NormalizedCanonicalFuchsianModel hg e m) ↔ 0 < P.sign := by
  exact nonempty_normalizedCanonicalModel_iff_positive_endpoint hg e m P.model P.liftBase
    P.liftBase_proj P.matrices P.represents (P.sign : ℂ) ∞ (0 : ℂ)
    P.alpha_attracting P.beta_attracting_repelling 1
    (by rw [map_one]; rfl) (by rw [map_one]; rfl) P.sign (by rw [map_one]; rfl)

/-- The endpoint sign is independent of all choices of signed model for
the same original marked point and ordered polygon. -/
theorem sign_eq_of_same_marked_point (P Q : SignedCanonicalFuchsianModel hg e m) : P.sign = Q.sign := by
  have hh := P.normalized_nonempty_iff_positive.symm.trans Q.normalized_nonempty_iff_positive
  rcases P.sign_eq with hp | hp <;> rcases Q.sign_eq with hq | hq
  · exact hp.trans hq.symm
  · have hc := hh.mp (by rw [hp]; norm_num)
    rw [hq] at hc
    norm_num at hc
  · have hc := hh.mpr (by rw [hq]; norm_num)
    rw [hp] at hc
    norm_num at hc
  · exact hp.trans hq.symm

end SignedCanonicalFuchsianModel
end LowDimensionalTopology.Geometry.Teichmuller
