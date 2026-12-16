module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDilationCover
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalModelConvexCore

/-! A positive projective normal form of the actual component stabilizer
and its actual open side supplies the whole original metric standard funnel. -/

public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action
open LowDimensionalTopology.Geometry.Teichmuller

/-- The real cut along the given open component is a metric half-annulus
when its actual full stabilizer and actual lifted side have the positive
projective normal form. Convexity and every completion field are produced. -/
theorem hubbardHalfAnnulusAlternative_of_projective_normal_form
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)
    (hP : IsOpen P) (hconn : IsPathConnected P)
    (q : complexMobiusGroup) (hq : q.val '' extendedUnitDisc = openHalfPlaneSet)
    (l : ℝ) (hl : 0 < l)
    (hgroup : Actions.subgroupConjugate q (pantsNielsenExtensionModel M P s).group =
      Subgroup.zpowers (stableAxisDilation l))
    (hside : geometricHalfPlaneChart
      (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)).asFuchsianDisc q hq ''
        ((pantsNielsenExtensionModel M P s).discCover ⁻¹' pantsNielsenKernel M P s) =
          {v : ℍ | 0 < v.re}) :
    ∃ hconv : HConvex ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹' pantsNielsenKernel M P s),
      HubbardHalfAnnulusAlternative (hubbardConvexCutCompletion M P s hP hconn hconv) := by
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  let D := (originalHyperbolicDiscGroup N).asFuchsianDisc
  let c := geometricHalfPlaneChart D q hq
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  obtain ⟨B, hB, hfiber⟩ := N.exists_SL_dilation_fibers q hq l hgroup
  have hEcoe (v : ℍ) : (E v).val = cayleyMobius.val (halfPlaneBoundaryPoint v) := by
    change (E v).val = cayleyMobius.val (((v : ℂ) : ExtendedComplex))
    rw [cayleyMobius_apply, extendedCayley_halfPlane]
    exact discFiniteHomeomorph_symm_coe (halfPlaneToDisc v)
  have hchart (v : ℍ) : c (E v) = B • v := by
    apply UpperHalfPlane.ext
    apply OnePoint.coe_injective
    change halfPlaneBoundaryPoint (c (E v)) = halfPlaneBoundaryPoint (B • v)
    calc
      _ = q.val (E v).val := geometricHalfPlaneChart_extended D q hq (E v)
      _ = q.val (cayleyMobius.val (halfPlaneBoundaryPoint v)) := congrArg q.val (hEcoe v)
      _ = _ := (hB v).symm
  have hK : N.halfPlaneCover ⁻¹' K = {v : ℍ | 0 < (B • v).re} := by
    ext v
    have he : c (E v) ∈ c '' (N.discCover ⁻¹' K) ↔ E v ∈ N.discCover ⁻¹' K :=
      c.injective.mem_set_image
    rw [hside] at he
    change 0 < (c (E v)).re ↔ N.halfPlaneCover v ∈ K at he
    rw [hchart] at he
    exact he.symm
  have hlam : 1 < Real.exp (l / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  refine ⟨hK.symm ▸ hConvex_SL_positive_halfPlane B, ?_⟩
  exact hubbardHalfAnnulusAlternative_of_dilation_fibers M P s hP hconn B hK
    (Real.exp (l / 2)) hlam hfiber

end LowDimensionalTopology.Geometry.Surfaces
