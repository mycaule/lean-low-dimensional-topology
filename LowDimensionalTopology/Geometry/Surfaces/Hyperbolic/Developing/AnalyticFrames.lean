module
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifoldEquivalences
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.LocalIsometryClassification
public import LowDimensionalTopology.External.LiZhongQC.Ch06.S22_RiemannSurfaces

/-! The existing genuine analytic H-isometry group and its discrete developing
frames, extracted unchanged from the original Nielsen developing modules. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces
/-- Actual analytic hyperbolic isometries, as faithful homeomorphisms rather
than nonunique real matrix representatives. -/
def halfPlaneAnalyticIsometryGroup : Subgroup (ℍ ≃ₜ ℍ) where
  carrier := {f | Isometry f ∧
    RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ) f}
  one_mem' := ⟨isometry_id, RiemannAnalyticMap.id _⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩
  inv_mem' := by
    intro f hf
    change Isometry (f.symm : ℍ → ℍ) ∧
      RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ) f.symm
    refine ⟨?_, riemannAnalyticMap_homeomorph_symm f hf.2⟩
    intro x y
    have h := hf.1 (f.symm x) (f.symm y)
    simpa only [f.apply_symm_apply] using h.symm

/-- The actual action of an invertible real matrix is a homeomorphism. -/
def realGLActionHomeomorph (g : GL (Fin 2) ℝ) : ℍ ≃ₜ ℍ where
  toFun := (g • ·)
  invFun := (g⁻¹ • ·)
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  continuous_toFun := (Hyperbolic.realGL_isometry g).continuous
  continuous_invFun := (Hyperbolic.realGL_isometry g⁻¹).continuous

def positiveRealGLAnalyticIsometry (g : GL (Fin 2) ℝ) (hdet : 0 < g.det.val) :
    halfPlaneAnalyticIsometryGroup :=
  ⟨realGLActionHomeomorph g, Hyperbolic.realGL_isometry g,
    riemannAnalyticMap_of_contMDiff_ofManifold
      (LiZhongQC.k22u_mdifferentiable_contMDiff (UpperHalfPlane.mdifferentiable_smul hdet))⟩

/-- A discrete copy of the group of actual analytic hyperbolic isometries.
The usual topology on the isometry group is not asserted to be discrete. -/
def NielsenDevelopingFrame : Type := halfPlaneAnalyticIsometryGroup

instance : Group NielsenDevelopingFrame := inferInstanceAs (Group halfPlaneAnalyticIsometryGroup)
instance : TopologicalSpace NielsenDevelopingFrame := ⊥
instance : DiscreteTopology NielsenDevelopingFrame := ⟨rfl⟩

def NielsenDevelopingFrame.ofIsometry (g : halfPlaneAnalyticIsometryGroup) : NielsenDevelopingFrame := g

def developingFrameHomeomorph : NielsenDevelopingFrame →* (ℍ ≃ₜ ℍ) where
  toFun k := (show halfPlaneAnalyticIsometryGroup from k).val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem developingFrameHomeomorph_isometry (k : NielsenDevelopingFrame) :
    Isometry (developingFrameHomeomorph k) := (show halfPlaneAnalyticIsometryGroup from k).property.1

theorem developingFrameHomeomorph_analytic (k : NielsenDevelopingFrame) :
    RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
      (developingFrameHomeomorph k) := (show halfPlaneAnalyticIsometryGroup from k).property.2

end LowDimensionalTopology.Geometry.Surfaces
