module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ClosedSurfaceFiniteDiscAvoidance

/-! Finite specified points admit disjoint genuine closed disc
neighbourhoods inside any prescribed open part of a closed surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Metric
namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface

/-- The specified centres, rather than merely some points of an open set,
lie inside pairwise disjoint actual closed surface discs. -/
theorem exists_disjoint_closed_disc_neighborhoods
    {S ι : Type} [TopologicalSpace S] [Finite ι]
    (hS : IsClosedSurface S) (p : ι → S) (hinj : Function.Injective p)
    (W : Set S) (hW : IsOpen W) (hp : ∀ i, p i ∈ W) :
    ∃ C : ι → Set S,
      (∀ i, IsClosedDisc (C i)) ∧ (∀ i, p i ∈ interior (C i)) ∧
      (∀ i, C i ⊆ W) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) := by
  classical
  let := hS.2.1
  obtain ⟨U, hU, hsep⟩ := (Set.finite_range p).t2_separation
  have hdisc (i : ι) : ∃ C : Set S, IsClosedDisc C ∧ p i ∈ interior C ∧ C ⊆ U (p i) ∩ W := by
    obtain ⟨V, h, g, c, hVU, hg0⟩ := (hS.2.2 (p i)).exists_ballChart
      ((hU (p i)).2.inter hW) ⟨(hU (p i)).1, hp i⟩ (R := 2) (by norm_num)
    have hball : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
    let C := g '' closedBall (0 : ℂ) 1
    have hC : IsClosedDisc C := (c.image_disc isClosedDisc_closedBall.1 hball).1
    have hop : IsOpen (g '' ball (0 : ℂ) 1) :=
      c.isOpen_image isOpen_ball (ball_subset_ball (by norm_num))
    have hsub : g '' ball (0 : ℂ) 1 ⊆ C := image_mono ball_subset_closedBall
    have hpC : p i ∈ g '' ball (0 : ℂ) 1 := ⟨0, mem_ball_self (by norm_num), hg0⟩
    refine ⟨C, hC, interior_maximal hsub hop hpC, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hVU (c.gm (hball hz))
  choose C hC hpC hCW using hdisc
  refine ⟨C, hC, hpC, fun i => (hCW i).trans inter_subset_right, ?_⟩
  intro i j hij
  exact (hsep (mem_range_self i) (mem_range_self j) (fun h => hij (hinj h))).mono
    ((hCW i).trans inter_subset_left) ((hCW j).trans inter_subset_left)

end LowDimensionalTopology.Geometry.Surfaces
