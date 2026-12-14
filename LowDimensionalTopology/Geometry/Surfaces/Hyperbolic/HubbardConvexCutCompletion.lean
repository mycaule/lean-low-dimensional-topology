module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardOpenLiftLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutInclusion
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutInclusion

/-! The actual closed-lift quotient is a metric completion of the unchanged
original open connected piece whenever its actual full lift is convex.
Every field of the original HubbardCutCompletion contract is constructed. -/

public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)

theorem hubbardCutInclusion_edist (hP : IsOpen P) (hconn : IsPathConnected P) (a b : P) :
    (letI := hubbardCutClosedMetric M P s;
      edist (hubbardCutInclusion M P s hP hconn a) (hubbardCutInclusion M P s hP hconn b)) =
        ENNReal.ofReal ((pantsNielsenExtensionModel M P s).distance
          (openLiftKernelHomeomorph M P s hP hconn a).val
          (openLiftKernelHomeomorph M P s hP hconn b).val) := by
  let := (pantsNielsenExtensionModel M P s).metricSpace
  let := hubbardCutClosedMetric M P s
  rw [edist_dist]
  apply congrArg ENNReal.ofReal
  change dist
    ((hubbardCutClosedKernelHomeomorph M P s) (hubbardCutInclusion M P s hP hconn a))
    ((hubbardCutClosedKernelHomeomorph M P s) (hubbardCutInclusion M P s hP hconn b)) = _
  simp only [hubbardCutInclusion, Function.comp_apply, Homeomorph.apply_symm_apply]
  rfl

/-- A real completion of the same open region on the literal closed-lift
quotient, preserving its original topology and full original-atlas BV distance. -/
def hubbardConvexCutCompletion (hP : IsOpen P) (hconn : IsPathConnected P)
    (hconv : HConvex ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹'
      pantsNielsenKernel M P s)) : HubbardCutCompletion M P s where
  metric := hubbardCutClosedMetric M P s
  topology_eq := hubbardCutClosedMetric_topology M P s
  complete := hubbardCutClosedMetric_complete M P s
  inclusion := hubbardCutInclusion M P s hP hconn
  inclusion_open := hubbardCutInclusion_isOpenEmbedding M P s hP hconn
  inclusion_dense := hubbardCutInclusion_denseRange M P s hP hconn
  inclusion_range := hubbardCutInclusion_range M P s hP hconn
  projection := hubbardCutOriginalProjection M P s
  projection_lift := hubbardCutOriginalProjection_lift M P s
  inclusion_lift := hubbardCutInclusion_lift M P s hP hconn
  projection_inclusion := hubbardCutOriginalProjection_inclusion M P s hP hconn
  distance_original a b := (hubbardCutInclusion_edist M P s hP hconn a b).trans
    (openLiftKernel_hubbard_lengthInf_eq_distance M P s hP hconn hconv a b).symm

end LowDimensionalTopology.Geometry.Surfaces
