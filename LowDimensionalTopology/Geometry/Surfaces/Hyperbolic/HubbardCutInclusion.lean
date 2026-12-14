module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardClosedLiftMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OpenLiftKernelIdentification

/-! The actual original open region embeds densely into its actual closed-lift
cut quotient. The projection back to the original ambient surface commutes
pointwise with both the open and closed lift projections. -/

public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)

/-- Inclusion of the unchanged open region into the actual cut quotient. -/
def hubbardCutInclusion (hP : IsOpen P) (hconn : IsPathConnected P) :
    P → HubbardCut M P s :=
  (hubbardCutClosedKernelHomeomorph M P s).symm ∘
    Set.inclusion (subset_closure : pantsNielsenKernel M P s ⊆ closure (pantsNielsenKernel M P s)) ∘
      openLiftKernelHomeomorph M P s hP hconn

theorem hubbardCutInclusion_isOpenEmbedding (hP : IsOpen P) (hconn : IsPathConnected P) :
    IsOpenEmbedding (hubbardCutInclusion M P s hP hconn) :=
  (hubbardCutClosedKernelHomeomorph M P s).symm.isOpenEmbedding.comp
    ((IsOpenEmbedding.inclusion subset_closure
      ((isOpen_openLiftKernel M P s hP).preimage continuous_subtype_val)).comp
        (openLiftKernelHomeomorph M P s hP hconn).isOpenEmbedding)

theorem hubbardCutInclusion_denseRange (hP : IsOpen P) (hconn : IsPathConnected P) :
    DenseRange (hubbardCutInclusion M P s hP hconn) := by
  have hd : DenseRange (Set.inclusion
      (subset_closure : pantsNielsenKernel M P s ⊆ closure (pantsNielsenKernel M P s))) :=
    (denseRange_inclusion_iff subset_closure).mpr subset_rfl
  exact (hubbardCutClosedKernelHomeomorph M P s).symm.surjective.denseRange.comp
    (hd.comp (openLiftKernelHomeomorph M P s hP hconn).surjective.denseRange
      (continuous_inclusion subset_closure))
    (hubbardCutClosedKernelHomeomorph M P s).symm.continuous

theorem hubbardCutInclusion_lift (hP : IsOpen P) (hconn : IsPathConnected P)
    (u : connectedComponentIn (M.discCover ⁻¹' P) s.val) :
    hubbardCutInclusion M P s hP hconn
      ⟨M.discCover u.val, connectedComponentIn_subset (M.discCover ⁻¹' P) s.val u.property⟩ =
        hubbardOpenCutProjection M P s u := by
  apply (hubbardCutClosedKernelHomeomorph M P s).injective
  apply Subtype.ext
  change ((hubbardCutClosedKernelHomeomorph M P s)
    ((hubbardCutClosedKernelHomeomorph M P s).symm _)).val = _
  rw [Homeomorph.apply_symm_apply]
  exact (openLiftKernelHomeomorph_projection M P s hP hconn u).trans
    (hubbardCutClosedKernelHomeomorph_projection M P s ⟨u.val, subset_closure u.property⟩).symm

theorem hubbardCutInclusion_range (hP : IsOpen P) (hconn : IsPathConnected P) :
    range (hubbardCutInclusion M P s hP hconn) = range (hubbardOpenCutProjection M P s) := by
  apply subset_antisymm
  · rintro w ⟨p, rfl⟩
    obtain ⟨u, hu⟩ := (pantsNielsenExtensionModel M P s).discCover_surjective
      (openLiftKernelHomeomorph M P s hP hconn p).val
    have huC : u ∈ connectedComponentIn (M.discCover ⁻¹' P) s.val := by
      rw [← pantsNielsenExtensionModel_preimage_kernel M P s]
      change (pantsNielsenExtensionModel M P s).discCover u ∈ pantsNielsenKernel M P s
      rw [hu]
      exact (openLiftKernelHomeomorph M P s hP hconn p).property
    let p' : P := ⟨M.discCover u, connectedComponentIn_subset (M.discCover ⁻¹' P) s.val huC⟩
    have hpp : p' = p := (openLiftKernelHomeomorph M P s hP hconn).injective
      (Subtype.ext ((openLiftKernelHomeomorph_projection M P s hP hconn ⟨u, huC⟩).trans hu))
    exact ⟨⟨u, huC⟩, (hubbardCutInclusion_lift M P s hP hconn ⟨u, huC⟩).symm.trans
      (congrArg (hubbardCutInclusion M P s hP hconn) hpp)⟩
  · rintro w ⟨u, rfl⟩
    exact ⟨⟨M.discCover u.val, connectedComponentIn_subset (M.discCover ⁻¹' P) s.val u.property⟩,
      hubbardCutInclusion_lift M P s hP hconn u⟩

/-- Actual projection from the cut to the unchanged original ambient surface. -/
def hubbardCutOriginalProjection : C(HubbardCut M P s, X) :=
  (pantsNielsenExtensionProjection M P s).comp
    ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(closure (pantsNielsenKernel M P s), PantsNielsenExtension M P s)).comp
      (ContinuousMap.ofClass (hubbardCutClosedKernelHomeomorph M P s)))

theorem hubbardCutOriginalProjection_lift (u : hubbardClosedLift M P s) :
    hubbardCutOriginalProjection M P s (hubbardCutProjection M P s u) = M.discCover u.val := by
  change pantsNielsenExtensionProjection M P s
    ((hubbardCutClosedKernelHomeomorph M P s) (hubbardCutProjection M P s u)).val = _
  rw [hubbardCutClosedKernelHomeomorph_projection, pantsNielsenExtensionProjection_discCover]

theorem hubbardCutOriginalProjection_inclusion (hP : IsOpen P) (hconn : IsPathConnected P)
    (p : P) :
    hubbardCutOriginalProjection M P s (hubbardCutInclusion M P s hP hconn p) = p.val := by
  change pantsNielsenExtensionProjection M P s
    ((hubbardCutClosedKernelHomeomorph M P s)
      ((hubbardCutClosedKernelHomeomorph M P s).symm _)).val = _
  rw [Homeomorph.apply_symm_apply]
  exact openLiftKernelHomeomorph_original_projection M P s hP hconn p

end LowDimensionalTopology.Geometry.Surfaces
