module
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.OpenLineCoincidence
public import Mathlib.Topology.Connected.Clopen

/-! A closed set which is locally a complete hyperbolic line contains the
whole continuation of each of its line germs. The parameter argument uses
only closedness, local equality, and uniqueness of a line through two points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Local complete-line germs of a closed set extend to actual complete lines. -/
theorem HalfPlaneLine.subset_of_closed_locally_lines
    {B : Set ℍ} (hB : IsClosed B)
    (hloc : ∀ z ∈ B, ∃ K : HalfPlaneLine, z ∈ K.carrier ∧
      ∃ W : Set ℍ, IsOpen W ∧ z ∈ W ∧ B ∩ W = K.carrier ∩ W)
    (L : HalfPlaneLine) (O : Set ℍ) (hO : IsOpen O)
    (hne : (L.carrier ∩ O).Nonempty) (hsub : L.carrier ∩ O ⊆ B) :
    L.carrier ⊆ B := by
  obtain ⟨γ, hγiso, hγrange⟩ := L.exists_isometric_param
  let T : Set ℝ := interior (γ ⁻¹' B)
  have hTo : IsOpen T := isOpen_interior
  have hTc : IsClosed T := by
    apply isClosed_of_closure_subset
    intro t ht
    have htB : γ t ∈ B := closure_minimal interior_subset
      (hB.preimage hγiso.continuous) ht
    obtain ⟨K, _htK, W, hWo, htW, hBW⟩ := hloc (γ t) htB
    have hVopen : IsOpen (γ ⁻¹' W ∩ T) :=
      (hWo.preimage hγiso.continuous).inter hTo
    obtain ⟨a, haW, haT⟩ := mem_closure_iff.mp ht (γ ⁻¹' W)
      (hWo.preimage hγiso.continuous) htW
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds ⟨haW, haT⟩)
    let b : ℝ := a + ε / 2
    have hbV : b ∈ γ ⁻¹' W ∩ T := by
      apply hball
      change dist (a + ε / 2) a < ε
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith
    have hab : γ a ≠ γ b := by
      intro he
      have hh := hγiso.injective he
      dsimp only [b] at hh
      linarith
    have hKmem (u : ℝ) (huW : γ u ∈ W) (huT : u ∈ T) : γ u ∈ K.carrier := by
      have hmem : γ u ∈ B ∩ W := ⟨(interior_subset (s := γ ⁻¹' B) huT), huW⟩
      rw [hBW] at hmem
      exact hmem.1
    have hLK : L = K := L.eq_of_two_points K hab
      (hγrange ▸ mem_range_self a) (hγrange ▸ mem_range_self b)
      (hKmem a haW haT) (hKmem b hbV.1 hbV.2)
    have hpre : γ ⁻¹' W ⊆ γ ⁻¹' B := by
      intro u hu
      have huL : γ u ∈ L.carrier := hγrange ▸ mem_range_self u
      rw [hLK] at huL
      exact ((congrArg (fun C : Set ℍ => γ u ∈ C) hBW).mpr ⟨huL, hu⟩).1
    exact (hWo.preimage hγiso.continuous).subset_interior_iff.mpr hpre htW
  have hTne : T.Nonempty := by
    obtain ⟨z, hzL, hzO⟩ := hne
    obtain ⟨t, rfl⟩ := hγrange.symm ▸ hzL
    refine ⟨t, (hO.preimage hγiso.continuous).subset_interior_iff.mpr ?_ hzO⟩
    intro u hu
    exact hsub ⟨hγrange ▸ mem_range_self u, hu⟩
  have hTall : T = univ := (show IsClopen T from ⟨hTc, hTo⟩).eq_univ hTne
  intro z hz
  obtain ⟨t, rfl⟩ := hγrange.symm ▸ hz
  exact interior_subset (s := γ ⁻¹' B) (show t ∈ T from hTall ▸ mem_univ t)

/-- Every point of a closed set with local line germs lies on a whole line
contained in that same set. -/
theorem exists_line_subset_of_closed_locally_lines
    {B : Set ℍ} (hB : IsClosed B)
    (hloc : ∀ z ∈ B, ∃ K : HalfPlaneLine, z ∈ K.carrier ∧
      ∃ W : Set ℍ, IsOpen W ∧ z ∈ W ∧ B ∩ W = K.carrier ∩ W)
    (z : ℍ) (hz : z ∈ B) :
    ∃ L : HalfPlaneLine, z ∈ L.carrier ∧ L.carrier ⊆ B := by
  obtain ⟨L, hzL, W, hWo, hzW, hBW⟩ := hloc z hz
  refine ⟨L, hzL, L.subset_of_closed_locally_lines hB hloc W hWo ⟨z, hzL, hzW⟩ ?_⟩
  intro w hw
  rw [← hBW] at hw
  exact hw.1

/-- A full line in a locally-line set is one entire connected component,
not just a connected subset of that component. -/
theorem HalfPlaneLine.connectedComponentIn_eq_of_locally_lines
    {B : Set ℍ}
    (hloc : ∀ z ∈ B, ∃ K : HalfPlaneLine, z ∈ K.carrier ∧
      ∃ W : Set ℍ, IsOpen W ∧ z ∈ W ∧ B ∩ W = K.carrier ∩ W)
    (L : HalfPlaneLine) (hLB : L.carrier ⊆ B) (z : ℍ) (hzL : z ∈ L.carrier) :
    connectedComponentIn B z = L.carrier := by
  obtain ⟨γ, hγiso, hγrange⟩ := L.exists_isometric_param
  have hLclosed : IsClosed L.carrier := hγrange ▸ hγiso.isClosedEmbedding.isClosed_range
  have hLconn : IsPreconnected L.carrier := hγrange ▸ isPreconnected_range hγiso.continuous
  have hrelative : IsClopen ((Subtype.val : B → ℍ) ⁻¹' L.carrier) := by
    refine ⟨hLclosed.preimage continuous_subtype_val, ?_⟩
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨K, _hxK, W, hWo, hxW, hBW⟩ := hloc x.val x.property
    have hLK : L = K := halfPlaneLine_eq_of_open_segment K L W hWo ⟨x.val, hx, hxW⟩ (by
      intro w hw
      have hmem : w ∈ B ∩ W := ⟨hLB hw.1, hw.2⟩
      rw [hBW] at hmem
      exact hmem.1)
    apply Filter.mem_of_superset ((hWo.preimage continuous_subtype_val).mem_nhds hxW)
    intro y hy
    have hmem : y.val ∈ B ∩ W := ⟨y.property, hy⟩
    rw [hBW, ← hLK] at hmem
    exact hmem.1
  apply subset_antisymm
  · rw [connectedComponentIn_eq_image (hLB hzL)]
    rintro y ⟨v, hv, rfl⟩
    exact hrelative.connectedComponent_subset (show (⟨z, hLB hzL⟩ : B).val ∈ L.carrier from hzL) hv
  · exact hLconn.subset_connectedComponentIn hzL hLB

/-- The components of a closed locally-line set are precisely complete lines. -/
theorem exists_line_component_of_closed_locally_lines
    {B : Set ℍ} (hB : IsClosed B)
    (hloc : ∀ z ∈ B, ∃ K : HalfPlaneLine, z ∈ K.carrier ∧
      ∃ W : Set ℍ, IsOpen W ∧ z ∈ W ∧ B ∩ W = K.carrier ∩ W)
    (z : ℍ) (hz : z ∈ B) :
    ∃ L : HalfPlaneLine, z ∈ L.carrier ∧ connectedComponentIn B z = L.carrier := by
  obtain ⟨L, hzL, hLB⟩ := exists_line_subset_of_closed_locally_lines hB hloc z hz
  exact ⟨L, hzL, L.connectedComponentIn_eq_of_locally_lines hloc hLB z hzL⟩

end LowDimensionalTopology.Geometry.Hyperbolic
