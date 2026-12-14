module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsWholeModelEquivalence
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalPantsExistence

/-! Every original pants, in its own unchanged chosen-lift extension, is
analytically identified with an actual annular pants quotient. All choices
come from the three original full cuff lengths and the proved normalization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian

/-- The actual whole annular model exists for arbitrary original pants.
No normalization, boundary-length certificate, or comparison map is assumed. -/
theorem originalPants_exists_annular_whole_equivalence
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X)
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P) :
    ∃ E r x : ℝ, ∃ hE : 1 < E, ∃ hr : 0 < r,
      ∃ hin : 1 + r < x, ∃ hout : x + r < E,
      let G := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
      let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
      ∃ f : PantsNielsenExtension M P z ≃ₜ MobiusDomainQuotient G.domain,
        RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
          (threeBoundaryQuotientRiemannSurface G).toRiemannAtlas f ∧
        f '' pantsNielsenKernel M P z = threeBoundaryOpenCore G hNE := by
  classical
  let hK := pantsOriginalKernel_isHyperbolicPairOfPants M P z hP
  let eK := hK.2.2.1.some
  obtain ⟨q, _W, hq, hqinj, hqall, _hcluster, _hW⟩ :=
    pantsOriginalKernel_cuffs_with_planar_end_neighborhoods M P z hP eK
  obtain ⟨E, r, x, hE, hr, hin, hout, c, hcP, _hccompact, hc, hcinj, hcall⟩ :=
    exists_prescribed_original_annular_pants_unconditional
      (q 0).length.toReal (q 1).length.toReal (q 2).length.toReal
      (q 0).length_toReal_pos (q 1).length_toReal_pos (q 2).length_toReal_pos
  let G := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
  let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
  let hno := annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout
  let N := threeBoundaryQuotientModel G hno
  let U := threeBoundaryOpenCore G hNE
  have hconn : IsConnected (N.discCover ⁻¹' U) :=
    threeBoundaryQuotientModel_preimage_openCore_isConnected G hNE hno
  let w : N.discCover ⁻¹' U := ⟨hconn.nonempty.choose, hconn.nonempty.choose_spec⟩
  have hreal (i : Fin 3) : ENNReal.ofReal (q i).length.toReal = (q i).length :=
    ENNReal.ofReal_toReal (ne_of_lt (ENNReal.toReal_pos_iff.mp (q i).length_toReal_pos).2)
  have hlen (i : Fin 3) : (q i).length = (c i).length := by
    rw [(hc i).2.2]
    fin_cases i
    · simpa using (hreal 0).symm
    · simpa using (hreal 1).symm
    · simpa using (hreal 2).symm
  obtain ⟨f, hf, hfk, _hcuffs⟩ :=
    originalPants_equivalence_to_whole_model_of_cuff_lengths M N P U hP hcP z w hconn.2
      q c hq (fun i => (hc i).2.1) hqinj hcinj hqall hcall hlen
  exact ⟨E, r, x, hE, hr, hin, hout, f, hf, hfk⟩

end LowDimensionalTopology.Geometry.Surfaces
