module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Path

/-! In a length metric, restricting paths to an open region preserves
point distances on a sufficiently small neighbourhood of every region point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval ENNReal

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- The actual infimum of variations over paths in an open region locally
agrees with the original point distance. -/
theorem exists_local_region_variationInf_eq_edist
    {X : Type*} [MetricSpace X]
    (hlength : ∀ x y : X, edist x y = ⨅ γ : Path x y, eVariationOn γ univ)
    (P : Set X) (hP : IsOpen P) (x : X) (hx : x ∈ P) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ P ∧
      ∀ a b : P, a.val ∈ V → b.val ∈ V →
        (⨅ γ : Path a.val b.val, ⨅ (_hγ : ∀ t : I, γ t ∈ P), eVariationOn γ univ) =
          edist a.val b.val := by
  obtain ⟨r, hr, hrP⟩ := Metric.mem_nhds_iff.mp (hP.mem_nhds hx)
  refine ⟨Metric.ball x (r / 4), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_, ?_⟩
  · exact (Metric.ball_subset_ball (by linarith)).trans hrP
  · intro a b ha hb
    have ha' : dist a.val x < r / 4 := ha
    have hb' : dist b.val x < r / 4 := hb
    have hab : dist a.val b.val < r / 2 := by
      have h := dist_triangle a.val x b.val
      rw [dist_comm x b.val] at h
      linarith
    apply le_antisymm
    · apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _hfinite
      let R : ℝ := min (dist a.val b.val + (ε : ℝ)) (r / 2)
      have hε' : 0 < (ε : ℝ) := hε
      have hdR : dist a.val b.val < R := lt_min (by linarith) hab
      have hR : 0 < R := lt_of_le_of_lt dist_nonneg hdR
      have hi : (⨅ γ : Path a.val b.val, eVariationOn γ univ) < ENNReal.ofReal R := by
        rw [← hlength]
        exact edist_lt_ofReal.mpr hdR
      obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hi
      have hmem (t : I) : γ t ∈ P := by
        apply hrP
        have ht : edist a.val (γ t) ≤ eVariationOn γ univ := by
          simpa only [γ.source] using eVariationOn.edist_le γ (mem_univ (0 : I)) (mem_univ t)
        have hdt : dist a.val (γ t) < R := edist_lt_ofReal.mp (ht.trans_lt hγ)
        have hRr : R ≤ r / 2 := min_le_right _ _
        have htri := dist_triangle (γ t) a.val x
        rw [dist_comm (γ t) a.val] at htri
        change dist (γ t) x < r
        linarith
      calc
        (⨅ γ : Path a.val b.val, ⨅ (_hγ : ∀ t : I, γ t ∈ P), eVariationOn γ univ) ≤
            eVariationOn γ univ := iInf_le_of_le γ (iInf_le _ hmem)
        _ ≤ ENNReal.ofReal R := hγ.le
        _ ≤ ENNReal.ofReal (dist a.val b.val + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ = edist a.val b.val + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add dist_nonneg (by positivity), edist_dist]
          simp
    · apply le_iInf
      intro γ
      apply le_iInf
      intro _hγ
      simpa only [γ.source, γ.target] using eVariationOn.edist_le γ (mem_univ (0 : I)) (mem_univ (1 : I))

end LowDimensionalTopology.Geometry.Auxiliary.Topology
