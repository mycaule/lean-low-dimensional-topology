/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnnularModel
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeamFootUniqueness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringIsometryRectifiableTransport
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalPantsReflection
public import LowDimensionalTopology.Geometry.Surfaces.Topology.HomeomorphInvolutionTransport
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AntianalyticMapTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPhaseConjugacy

/-! The genuine reflection of each original intrinsic pants, on its whole
Nielsen extension and in its own specified atlas and hyperbolic model.
The same actual reflection fixes the ordered feet of every original
shortest seam between two distinct labelled cuffs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {global : Fin 3 → OriginalClosedGeodesic M}

/-- The unchanged intrinsic pants admits a whole antiholomorphic
involution preserving its actual kernel and each prescribed cuff. Its
covering isometry is constructed from the actual annular comparison. -/
theorem OriginalFNIntrinsicPants.exists_whole_reflection_and_phase
    (D : OriginalFNIntrinsicPants M C global) :
    ∃ (J : D.Extension ≃ₜ D.Extension) (ι : ℍ ≃ᵢ ℍ),
      RiemannAntianalyticMap D.riemannSurface.toRiemannAtlas D.riemannSurface.toRiemannAtlas J ∧
      Function.Involutive J ∧
      (∀ u, D.model.halfPlaneCover (ι u) = J (D.model.halfPlaneCover u)) ∧
      J '' D.kernel = D.kernel ∧ J '' closure D.kernel = closure D.kernel ∧
      ∃ hJcuff : ∀ i, J '' range (D.cuff i).curve = range (D.cuff i).curve,
        ∀ i (a b : range (D.cuff i).curve),
          originalCuffTwistPhase (D.cuff i) (D.simple i)
            (originalCuffReflectionFoot (D.cuff i) J (hJcuff i) a)
            (originalCuffReflectionFoot (D.cuff i) J (hJcuff i) b) =
              (originalCuffTwistPhase (D.cuff i) (D.simple i) a b)⁻¹ := by
  obtain ⟨E, r, x, hE, hr, hin, hout, f, A, hf, hK, _hcl, hcover, _hdist, hlabels⟩ :=
    D.exists_annular_whole_model
  let G := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
  let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
  let N := threeBoundaryQuotientModel G
    (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
  let J₀ := annularPairDiscQuotientReflection E r x hE hr hin hout
  let L := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 0
  let J := homeomorphConjugation f.symm J₀
  let ι : ℍ ≃ᵢ ℍ := (hSLIsometry A).trans
    ((halfPlaneLineReflectionIsometry L).trans (hSLIsometry A⁻¹))
  have hJ₀ : RiemannAntianalyticMap
      (threeBoundaryQuotientRiemannSurface G).toRiemannAtlas
      (threeBoundaryQuotientRiemannSurface G).toRiemannAtlas J₀ :=
    ⟨J₀.continuous, annularPairDiscQuotientReflection_conj_differentiableOn_chart E r x hE hr hin hout⟩
  have hJa : RiemannAntianalyticMap D.riemannSurface.toRiemannAtlas
      D.riemannSurface.toRiemannAtlas J :=
    hJ₀.conjugate f.symm (riemannAnalyticMap_homeomorph_symm f hf)
  have hJi : Function.Involutive J := homeomorphConjugation_involutive f.symm J₀
    (annularPairDiscQuotientReflection_involutive E r x hE hr hin hout)
  have hpoint (z : D.Extension) : f (J z) = J₀ (f z) := f.apply_symm_apply _
  have himage (T : Set D.Extension) : f '' (J '' T) = J₀ '' (f '' T) := by
    rw [image_image, image_image]
    exact congrArg (fun p : D.Extension → MobiusDomainQuotient G.domain => p '' T)
      (funext hpoint)
  have hJK : J '' D.kernel = D.kernel := by
    apply Set.image_injective.mpr f.injective
    rw [himage, hK]
    exact annularPairDiscQuotientReflection_preserves_originalCore E r x hE hr hin hout
  have hJcuff (i : Fin 3) : J '' range (D.cuff i).curve = range (D.cuff i).curve := by
    have hc : ∃ z ∈ frontier (threeBoundaryOpenCore G hNE),
        connectedComponentIn (frontier (threeBoundaryOpenCore G hNE)) z = f '' range (D.cuff i).curve := by
      have hm := mem_image_of_mem (fun T : Set D.Extension => f '' T)
        (D.frontier_census ▸ mem_range_self i)
      rw [frontier_component_census_image, hK] at hm
      exact hm
    apply Set.image_injective.mpr f.injective
    rw [himage]
    exact annularPairDiscQuotientReflection_preserves_each_boundary_component E r x hE hr hin hout _ hc
  obtain ⟨q, hq, _hqcover, _hqinj, hqall, _c₀, _c₁, _hfeet, _hclock, hqphase⟩ :=
    annularPair_original_cuff_reflection_phases E r x hE hr hin hout
  obtain ⟨perm, hperm⟩ := hlabels (fun i => range (q i).curve) hqall
  choose hqJ hqinv using hqphase
  have hJphase (i : Fin 3) (a b : range (D.cuff i).curve) :
      originalCuffTwistPhase (D.cuff i) (D.simple i)
        (originalCuffReflectionFoot (D.cuff i) J (hJcuff i) a)
        (originalCuffReflectionFoot (D.cuff i) J (hJcuff i) b) =
          (originalCuffTwistPhase (D.cuff i) (D.simple i) a b)⁻¹ := by
    let B : range (D.cuff i).curve ≃ₜ range (q (perm i)).curve :=
      (f.image (range (D.cuff i).curve)).trans (Homeomorph.setCongr (hperm i))
    have hcompare := originalCuffTwistPhase_covering_trace_eq_or_inv
      (D.cuff i) (q (perm i)) (D.simple i) (hq (perm i)) f (hSLIsometry A) hcover (hperm i)
    have hcomm (c : range (D.cuff i).curve) :
        B (originalCuffReflectionFoot (D.cuff i) J (hJcuff i) c) =
          originalCuffReflectionFoot (q (perm i)) J₀ (hqJ (perm i)) (B c) :=
      Subtype.ext (hpoint c.val)
    exact circlePhase_inversion_of_signed_comparison
      (originalCuffTwistPhase (D.cuff i) (D.simple i))
      (originalCuffTwistPhase (q (perm i)) (hq (perm i))) B
      (originalCuffReflectionFoot (D.cuff i) J (hJcuff i))
      (originalCuffReflectionFoot (q (perm i)) J₀ (hqJ (perm i)))
      hcompare hcomm (hqinv (perm i)) a b
  refine ⟨J, ι, hJa, hJi, ?_, hJK, ?_, hJcuff, hJphase⟩
  · intro u
    apply f.injective
    calc
      f (D.model.halfPlaneCover (ι u)) = N.halfPlaneCover (A • ι u) := (hcover _).symm
      _ = N.halfPlaneCover ((halfPlaneLineReflectionIsometry L) (A • u)) := by
        congr 1
        change A • (A⁻¹ • ((halfPlaneLineReflectionIsometry L) (A • u))) = _
        rw [smul_inv_smul]
      _ = J₀ (N.halfPlaneCover (A • u)) :=
        (annularPairDiscQuotientReflection_halfPlaneCover E r x hE hr hin hout (A • u)).symm
      _ = J₀ (f (D.model.halfPlaneCover u)) := by rw [hcover]
      _ = f (J (D.model.halfPlaneCover u)) := (hpoint _).symm
  · rw [J.image_closure, hJK]

/-- The whole actual intrinsic reflection, retaining the same original
kernel and all three boundary labels. -/
theorem OriginalFNIntrinsicPants.exists_whole_reflection
    (D : OriginalFNIntrinsicPants M C global) :
    ∃ (J : D.Extension ≃ₜ D.Extension) (ι : ℍ ≃ᵢ ℍ),
      RiemannAntianalyticMap D.riemannSurface.toRiemannAtlas D.riemannSurface.toRiemannAtlas J ∧
      Function.Involutive J ∧
      (∀ u, D.model.halfPlaneCover (ι u) = J (D.model.halfPlaneCover u)) ∧
      J '' D.kernel = D.kernel ∧ J '' closure D.kernel = closure D.kernel ∧
      ∀ i, J '' range (D.cuff i).curve = range (D.cuff i).curve := by
  obtain ⟨J, ι, ha, hi, hcover, hK, hcl, hcuff, _hphase⟩ := D.exists_whole_reflection_and_phase
  exact ⟨J, ι, ha, hi, hcover, hK, hcl, hcuff⟩

/-- Any actual whole covering isometry preserving the three intrinsic
cuffs fixes the two endpoints of every given shortest original seam.
The proof compares the actual reflected seam with the original one. -/
theorem OriginalFNIntrinsicPants.whole_isometry_fixes_shortest_seam_endpoints
    (D : OriginalFNIntrinsicPants M C global)
    (J : D.Extension ≃ₜ D.Extension) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u, D.model.halfPlaneCover (ι u) = J (D.model.halfPlaneCover u))
    (hK : J '' D.kernel = D.kernel)
    (hcuff : ∀ i, J '' range (D.cuff i).curve = range (D.cuff i).curve)
    (i j : Fin 3) (hij : i ≠ j) (p : HyperbolicSurfaceC1CurvePiece D.model)
    (hp₀ : p.curve 0 ∈ range (D.cuff i).curve) (hp₁ : p.curve 1 ∈ range (D.cuff j).curve)
    (hmin : ∀ q : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range q.curve ⊆ closure D.kernel → q.curve 0 ∈ range (D.cuff i).curve →
      q.curve 1 ∈ range (D.cuff j).curve → ENNReal.ofReal p.length ≤ D.model.rectifiableCurveLength q) :
    J (p.curve 0) = p.curve 0 ∧ J (p.curve 1) = p.curve 1 := by
  obtain ⟨q, hq, _hlen, hqmin⟩ := D.model.exists_c1_shortest_image_of_covering_isometry D.model
    J ι hcover D.kernel (range (D.cuff i).curve) (range (D.cuff j).curve) p hmin
  rw [hK, hcuff i, hcuff j] at hqmin
  have hq₀ : q.curve 0 ∈ range (D.cuff i).curve := by
    rw [hq]
    exact hcuff i ▸ mem_image_of_mem J hp₀
  have hq₁ : q.curve 1 ∈ range (D.cuff j).curve := by
    rw [hq]
    exact hcuff j ▸ mem_image_of_mem J hp₁
  have hends := D.shortest_c1_seam_endpoints_unique i j hij q p hq₀ hq₁ hp₀ hp₁ hqmin hmin
  exact ⟨(hq 0).symm.trans hends.1, (hq 1).symm.trans hends.2⟩

end LowDimensionalTopology.Geometry.Teichmuller
