/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPhaseOneReflectionGluing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPhaseOneTarget
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMatchedPantsAnalyticPieces
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicCutAntianalyticRemovability

/-! The actual phase-one marked target has a global anticonformal
involution preserving every original labelled cuff and pants component.
The component reflections agree on the actual original quotient. Morera
removes the original geodesic cuffs from their antiholomorphicity proof. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
  {inc : OriginalFNCuffIncidence g}

set_option backward.isDefEq.respectTransparency false in
/-- Every actual original phase-one realization admits a genuine
anticonformal involution preserving its same labelled cuffs and pants.
No global reflection, local anti-map or boundary-matching certificate is
an input. -/
theorem OriginalFNRealization.exists_phase_one_anticonformal_involution
    (D : OriginalFNRealization M inc) (hphaseOne : ∀ j, D.phase j = 1) :
    ∃ J : X ≃ₜ X,
      @LiZhongQC.IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J ∧
      (∀ j, J '' range (D.cuff j).curve = range (D.cuff j).curve) ∧
      ∀ a, J '' (D.component a).val = (D.component a).val := by
  obtain ⟨J, Jp, hJi, hcuffs, hcomponents, hanti, _hK, hproj⟩ :=
    D.exists_phase_one_reflection_homeomorph hphaseOne
  let L := range (fun j => range (D.cuff j).curve)
  let Z (a : Fin (2 * g - 2)) : Type := (D.component a).val
  let A (a : Fin (2 * g - 2)) :=
    (pantsOriginalRiemannSurface M (D.component a).val (D.pants a).pants).toRiemannAtlas
  let p (a : Fin (2 * g - 2)) : Z a → X := Subtype.val
  have hp (a : Fin (2 * g - 2)) : RiemannAnalyticMap (A a) R.toRiemannAtlas (p a) :=
    R.toRiemannAtlas.liftLocalHomeomorph_projection_analytic Subtype.val
      (D.pants a).pants.1.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hpl (a : Fin (2 * g - 2)) : IsLocalHomeomorph (p a) :=
    (D.pants a).pants.1.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hcover (x : X) (hx : x ∉ ⋃₀ L) : ∃ a, ∃ z : Z a, p a z = x := by
    let Q := connectedComponentIn (⋃₀ L)ᶜ x
    have hQ : Q ∈ geodesicComplementComponents L := component_mem_geodesicComplementComponents L hx
    obtain ⟨a, ha⟩ := D.component.surjective ⟨Q, hQ⟩
    have hQa : (D.component a).val = Q := congrArg Subtype.val ha
    have hxQ : x ∈ Q := mem_connectedComponentIn hx
    have hxa : x ∈ (D.component a).val := by rw [hQa]; exact hxQ
    exact ⟨a, ⟨x, hxa⟩, rfl⟩
  have hlocal (a : Fin (2 * g - 2)) : RiemannAntianalyticMap (A a) R.toRiemannAtlas (J ∘ p a) := by
    have ha := ((D.pants a).projection_analytic.comp_antianalytic (hanti a)).comp_analytic
      (D.pants a).kernelEmbedding_analytic
    have he : J ∘ p a = (D.pants a).projection ∘ Jp a ∘ (D.pants a).kernelEmbedding := by
      funext x
      change J x.val = (D.pants a).projection (Jp a ((D.pants a).kernelEmbedding x))
      rw [← (D.pants a).projection_kernelEmbedding x]
      exact hproj a ⟨(D.pants a).kernelEmbedding x, subset_closure ((D.pants a).kernelEmbedding_mem x)⟩
    rw [he]
    exact ha
  have hJa : RiemannAntianalyticMap R.toRiemannAtlas R.toRiemannAtlas J :=
    M.riemannAntianalyticMap_of_off_geodesicCut_cover (ι := Fin (2 * g - 2)) R.toRiemannSurface L
      (finite_range _) D.decomposing.pairwise_disjoint
      (fun _C hC => D.decomposing.exists_geodesic hC) J J.continuous Z A p hp hpl hcover hlocal
  exact ⟨J, hJa.isAnticonformalInvolution J hJi, hcuffs, hcomponents⟩

/-- Some actual positively smooth marked target for the complete original
ordered pants system has a genuine global anticonformal involution
preserving every original cuff and every original pants component. -/
theorem OriginalFNRealization.exists_marked_symmetric_reference
    (R : ClosedRiemannSurface X) (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (D₀ : OriginalFNRealization M inc) :
    ∃ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D)
      (J : m.carrier ≃ₜ m.carrier),
      @LiZhongQC.IsAnticonformalInvolution m.carrier inferInstance
        m.surface.toRiemannAtlas.toChartedSpace J ∧
      (∀ j, J '' range (D.cuff j).curve = range (D.cuff j).curve) ∧
      ∀ a, J '' (D.component a).val = (D.component a).val := by
  obtain ⟨m, N, D, t, _hlength, hphase⟩ := D₀.exists_marked_phase_one_target R hg hgenus
  obtain ⟨J, hJ, hcuffs, hcomponents⟩ := D.exists_phase_one_anticonformal_involution hphase
  exact ⟨m, N, D, t, J, hJ, hcuffs, hcomponents⟩

end LowDimensionalTopology.Geometry.Teichmuller
