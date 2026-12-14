module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteSmoothDiskNeighborhoods
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FinitePunctureExtension
public import LowDimensionalTopology.External.LeanPool.ClassificationOfSurfaces.Moise.PuncturedSurface

/-! Finite punctures preserve the actual path connectedness of the same
original Riemann surface. The global finite-puncture argument is reused from
LeanPool; its local hypotheses are produced from actual original disks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace LowDimensionalTopology.Geometry.Surfaces

private theorem smoothDisk_punctured_isPathConnected
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (d : SmoothDiskNeighborhood R) :
    IsPathConnected (d.openDisk \ {d.chart 0}) := by
  have hpc : IsPathConnected (ball (0 : ℂ) 1 \ {0}) := by
    apply (isOpen_ball.sdiff isClosed_singleton).isConnected_iff_isPathConnected.mp
    refine ⟨?_, complex_punctured_ball_preconnected 0 1 zero_lt_one⟩
    refine ⟨(1 / 2 : ℂ), ?_, ?_⟩ <;> norm_num [mem_ball, dist_eq_norm]
  have heq : d.chart '' (ball (0 : ℂ) 1 \ {0}) = d.openDisk \ {d.chart 0} := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      intro he
      exact hz0 (d.chart.injOn (d.closedBall_subset_source (ball_subset_closedBall hz))
        (d.closedBall_subset_source (mem_closedBall_self zero_le_one)) he)
    · rintro ⟨⟨z, hz, rfl⟩, hne⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      intro hz0
      exact hne (congrArg d.chart hz0)
  rw [← heq]
  have hc : ContinuousOn d.chart (ball (0 : ℂ) 1 \ {0}) :=
    d.chart.continuousOn.mono
      (fun _ hz => d.closedBall_subset_source (ball_subset_closedBall hz.1))
  exact hpc.image' hc

/-- The same original connected complex surface remains connected after
deleting any finite actual set. No classification or replacement surface is
needed: each deleted point has an actual punctured disk excluding the others. -/
theorem RiemannSurface.finite_complement_isConnected
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (F : Set X) (hF : F.Finite) : IsConnected Fᶜ := by
  let := R.t2Space
  let := R.connectedSpace
  apply LeanEval.Topology.ClassificationOfSurfaces.Moise.isConnected_compl_finite_of_locally_pathConnected hF
  intro p hp
  have hW : (F \ {p})ᶜ ∈ 𝓝 p := hF.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨d, hcenter, hsub⟩ := R.exists_smoothDiskNeighborhood_subset p (F \ {p})ᶜ hW
  have hopen : IsOpen d.openDisk := d.chart.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans d.closedBall_subset_source)
  have hsmall : d.openDisk ⊆ (F \ {p})ᶜ := by
    rintro x ⟨z, hz, rfl⟩
    exact hsub ⟨z, ball_subset_closedBall hz, rfl⟩
  have heq : d.openDisk \ F = d.openDisk \ {p} := by
    ext x
    constructor
    · rintro ⟨hx, hxF⟩
      exact ⟨hx, fun hxp => hxF (hxp ▸ hp)⟩
    · rintro ⟨hx, hxp⟩
      exact ⟨hx, fun hxF => hsmall hx ⟨hxF, hxp⟩⟩
  refine ⟨d.openDisk, hopen, ⟨0, mem_ball_self zero_lt_one, hcenter⟩, ?_⟩
  rw [heq, ← hcenter]
  exact smoothDisk_punctured_isPathConnected d

/-- The actual finite-point complement, with its original subtype topology,
is path connected. -/
theorem RiemannSurface.finitePuncture_pathConnected
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X) (P : Finset X) :
    PathConnectedSpace ↥((P : Set X)ᶜ) := by
  let := R.t2Space
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mp
    (P.finite_toSet.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp
      (R.finite_complement_isConnected P P.finite_toSet))

end LowDimensionalTopology.Geometry.Surfaces
