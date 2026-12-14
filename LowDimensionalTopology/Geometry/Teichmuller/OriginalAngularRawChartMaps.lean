/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCompactExteriorAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSignedAngularQCRealization

/-! Actual raw marking charts for the two-patch angular deformation atlas.
Outside the true compact support use the original native parameter; on
the whole canonical collar use its literal elementary inverse. Both are
real local homeomorphisms, holomorphic on their proved domains, and their
actual target images cover the entire deformed marked surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

/-- The two literal source parameters used by the raw target atlas. -/
def angularChartParameter (θ : Width) (t : ℝ) (b : Fin 2) : ℍ ≃ₜ ℍ :=
  if b = 0 then Homeomorph.refl ℍ else elementaryAngularHomeomorph θ (-t)

/-- The actual native domains of the two chart types. -/
def angularChartDomain {X : Type} [TopologicalSpace X] (p : ℍ → X) (s : ℝ) (b : Fin 2) : Set ℍ :=
  if b = 0 then p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ else hCanonicalRegion (hLogDilationSL s)

/-- The unchanged actual marked target point map in either native parameter. -/
def angularRawChartMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : ℍ → X) (m : X ≃ₜ Y) (θ : Width) (t : ℝ) (b : Fin 2) : ℍ → Y :=
  m ∘ p ∘ angularChartParameter θ t b

set_option backward.isDefEq.respectTransparency false in
/-- A literal holomorphic plane formula for a half-plane map implies its
native complex differentiability, with no derivative certificate. -/
theorem halfPlane_mdifferentiableAt_of_plane_formula
    (f : ℍ → ℍ) (G : ℂ → ℂ) (he : ∀ z, (f z : ℂ) = G z)
    (z : ℍ) (hG : DifferentiableAt ℂ G (z : ℂ)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := by
  have hm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ => G (w : ℂ)) z :=
    hG.mdifferentiableAt.comp z (UpperHalfPlane.mdifferentiable_coe z)
  have hvalue : G (z : ℂ) = (f z : ℂ) := (he z).symm
  have ho := (UpperHalfPlane.mdifferentiableAt_ofComplex ((f z).im_pos))
  rw [← hvalue] at ho
  have hc := ho.comp z hm
  have hpoint : (UpperHalfPlane.ofComplex ∘ (fun w : ℍ => G (w : ℂ))) = f := by
    funext w
    rw [Function.comp_apply, ← he w, UpperHalfPlane.ofComplex_apply]
  rwa [hpoint] at hc

set_option backward.isDefEq.respectTransparency false in
/-- The two actual raw chart domains are open, their actual maps are local
homeomorphisms, and their images cover the whole actual marked target. -/
theorem originalCuff_raw_chart_topology
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (m : X ≃ₜ Y) (t : ℝ) :
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let θ := canonicalBandWidth s hs
    (∀ b, IsOpen (angularChartDomain pQ s b) ∧ IsLocalHomeomorph (angularRawChartMap pQ m θ t b)) ∧
      ∀ y : Y, ∃ b : Fin 2, ∃ z ∈ angularChartDomain pQ s b, angularRawChartMap pQ m θ t b z = y := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  have hC := (originalCuff_projected_slopeBand_isCompact q hq hp A Q s hs hAΓ hcov hQA).isClosed
  constructor
  · intro b
    constructor
    · fin_cases b
      · exact hC.isOpen_compl.preimage hpQ.1.continuous
      · change IsOpen (hCanonicalRegion (hLogDilationSL s))
        rw [hCanonicalRegion_logDilation]
        exact isOpen_lt ((continuous_const.mul UpperHalfPlane.continuous_re).abs) UpperHalfPlane.continuous_im
    · exact m.isLocalHomeomorph.comp (hpQ.1.isLocalHomeomorph.comp
        (angularChartParameter θ t b).isLocalHomeomorph)
  · intro y
    by_cases h : m.symm y ∈ pQ '' closedCanonicalSlopeBand s
    · obtain ⟨z, hz, hpz⟩ := h
      refine ⟨1, elementaryMap θ t z, ?_, ?_⟩
      · change elementaryMap θ t z ∈ hCanonicalRegion (hLogDilationSL s)
        exact (elementaryMap_mem_canonical_strip_iff θ t s z).mpr
          (closedCanonicalSlopeBand_subset_strip s hz)
      · change m (pQ (elementaryMap θ (-t) (elementaryMap θ t z))) = y
        rw [(elementaryMap_inverse_continuous θ t).2.1, hpz, m.apply_symm_apply]
    · obtain ⟨z, hz⟩ := hpQ.2.2.1 (m.symm y)
      change pQ z = m.symm y at hz
      refine ⟨0, z, ?_, ?_⟩
      · change pQ z ∉ pQ '' closedCanonicalSlopeBand s
        rwa [hz]
      · change m (pQ z) = y
        rw [hz, m.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The two raw point maps of the SAME canonical QC marking are native
holomorphic on their actual proved domains. The target uniformization and
canonical lift are literal data already produced by the raw family. -/
theorem originalCuff_raw_chart_mdifferentiable
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (m : X ≃ₜ Y) (F : ℍ ≃ₜ ℍ) (t : ℝ)
    (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
      (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
    (hproj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F)) :
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    ∀ b z, z ∈ angularChartDomain pQ s b →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (angularRawChartMap pQ m (canonicalBandWidth s hs) t b) z := by
  let := R.toRiemannAtlas.toChartedSpace
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  let G := LiZhongQC.s27u_fSym (rightCosetCoefficientSum θ
    (Γ.map (MulAut.conj Q).toMonoidHom) s t)
  dsimp only
  intro b z hz
  have he (w : ℍ) : LiZhongQC.s27u_proj pQ m F (F w) = m (pQ w) := by
    change m (pQ (F.symm (F w))) = m (pQ w)
    rw [F.symm_apply_apply]
  fin_cases b
  · have hG := originalCuff_canonical_solution_holomorphic_outside_compact_support q hq hp
      A Q s hs hAΓ hcov hQA t
    have hU : IsOpen (angularCompactExteriorPlane pQ s) := by
      let := R.t2Space
      have hC := (originalCuff_projected_slopeBand_isCompact q hq hp A Q s hs hAΓ hcov hQA).isClosed
      exact UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
        (hC.isOpen_compl.preimage (LiZhongQC.adjustProjection_isUniformization hp Q).1.continuous)
    have hzU : (z : ℂ) ∈ angularCompactExteriorPlane pQ s := ⟨z, hz, rfl⟩
    have hmF := halfPlane_mdifferentiableAt_of_plane_formula F G hF z
      ((hG z hzU).differentiableAt (hU.mem_nhds hzU))
    have hc := (hproj (F z)).comp z hmF
    have heq : (LiZhongQC.s27u_proj pQ m F ∘ F) = angularRawChartMap pQ m θ t 0 := funext he
    rwa [heq] at hc
  · have hG := (originalCuff_canonical_half_corrections_holomorphic q hq hp A Q s hs hAΓ hcov hQA t).1
    let f : ℍ → ℍ := fun w => F (elementaryMap θ (-t) w)
    have hf (w : ℍ) : (f w : ℂ) = (G ∘ elementaryMapPlane θ (-t)) w := by
      rw [hF]
      simp only [Function.comp_apply, elementaryMapPlane_coe]
      rfl
    have hzU : (z : ℂ) ∈ normalizedCanonicalCollarPlane s := ⟨z, hz, rfl⟩
    have hmf := halfPlane_mdifferentiableAt_of_plane_formula f (G ∘ elementaryMapPlane θ (-t)) hf z
      ((hG z hzU).differentiableAt ((normalizedCanonicalCollarPlane_isOpen s).mem_nhds hzU))
    have hc := (hproj (f z)).comp z hmf
    have heq : (LiZhongQC.s27u_proj pQ m F ∘ f) = angularRawChartMap pQ m θ t 1 := by
      funext w
      exact he (elementaryMap θ (-t) w)
    rwa [heq] at hc

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
