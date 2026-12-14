module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.ProjectiveEnvelope
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # Countable affine-chart refinement of projective-valued analytic branches -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Projectivization
open scoped Topology LinearAlgebra.Projectivization

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope

open StraightRestrictions

theorem lift_ne_zero (p : Point) : lift p ≠ 0 :=
  fun he => one_ne_zero (show (1 : ℝ) = 0 from congrFun he 2)

def affinePoint (p : Point) : ℙ ℝ Column := Projectivization.mk ℝ (lift p) (lift_ne_zero p)

private theorem affinePoint_injective : Injective affinePoint := by
  intro p q he
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp he
  have hh := congrFun hc 2
  change c * 1 = 1 at hh
  rw [mul_one] at hh
  rw [hh, one_smul] at hc
  exact Prod.ext (congrFun hc 0).symm (congrFun hc 1).symm

/-- Real analyticity in homogeneous coordinates, using nonzero local analytic representatives. -/
structure ProjectiveBranch where
  domain : Set Vec
  isOpen : IsOpen domain
  map : Vec → ℙ ℝ Column
  analytic : ∀ x ∈ domain, ∃ v : Vec → Column, AnalyticAt ℝ v x ∧
    ∀ᶠ z in 𝓝 x, ∃ hz : v z ≠ 0, map z = Projectivization.mk ℝ (v z) hz

def ProjectiveBranch.finiteDomain (r : ProjectiveBranch) : Set Vec :=
  {x ∈ r.domain | ∃ p, r.map x = affinePoint p}

private theorem local_affine_branch (r : ProjectiveBranch) {x : Vec} (hx : x ∈ r.finiteDomain) :
    ∃ b : Branch, x ∈ b.domain ∧ b.domain ⊆ r.domain ∧
      ∀ z ∈ b.domain, r.map z = affinePoint (coords (b.map z)) := by
  obtain ⟨p, hp⟩ := hx.2
  obtain ⟨v, hv, hrep⟩ := r.analytic x hx.1
  obtain ⟨hne, hval⟩ := hrep.self_of_nhds
  obtain ⟨c, hcx⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp (hval.symm.trans hp)
  have hc : c ≠ 0 := by
    intro he
    rw [he, zero_smul] at hcx
    exact hne hcx.symm
  have hlast := congrFun hcx 2
  change c * 1 = v x 2 at hlast
  rw [mul_one] at hlast
  have h2 : v x 2 ≠ 0 := hlast ▸ hc
  have hcoord (i : Fin 3) : AnalyticAt ℝ (fun z => v z i) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt _).comp hv
  let q (z : Vec) : Point := (v z 0 / v z 2, v z 1 / v z 2)
  let R (z : Vec) := coords.symm (q z)
  have han : AnalyticAt ℝ R x := (coords.symm.toContinuousLinearMap.analyticAt _).comp
    (((hcoord 0).div (hcoord 2) h2).prod ((hcoord 1).div (hcoord 2) h2))
  have hloc : ∀ᶠ z in 𝓝 x, z ∈ r.domain ∧ AnalyticAt ℝ R z ∧ r.map z = affinePoint (coords (R z)) := by
    filter_upwards [r.isOpen.mem_nhds hx.1, han.eventually_analyticAt, hrep,
      (hcoord 2).continuousAt.eventually_ne h2] with z hz hR ⟨hne, he⟩ hn
    refine ⟨hz, hR, he.trans ?_⟩
    change Projectivization.mk ℝ (v z) hne = affinePoint (coords (coords.symm (q z)))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    refine ⟨v z 2, ?_⟩
    funext i
    fin_cases i
    · change v z 2 * (v z 0 / v z 2) = v z 0
      field_simp [hn]
    · change v z 2 * (v z 1 / v z 2) = v z 1
      field_simp [hn]
    · change v z 2 * 1 = v z 2
      exact mul_one _
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hloc
  let b : Branch := ⟨ball x ε, Metric.isOpen_ball, Metric.isPreconnected_ball, R, fun z hz => (hball hz).2.1⟩
  exact ⟨b, Metric.mem_ball_self hε, fun z hz => (hball hz).1, fun z hz => (hball hz).2.2⟩

theorem ProjectiveBranch.countable_affine_refinement (r : ProjectiveBranch) :
    ∃ C : Set Branch, C.Countable ∧
      (∀ b ∈ C, b.domain ⊆ r.domain ∧ ∀ z ∈ b.domain, r.map z = affinePoint (coords (b.map z))) ∧
      ∀ z ∈ r.finiteDomain, ∃ b ∈ C, z ∈ b.domain := by
  classical
  choose b hx hsub he using fun x : r.finiteDomain => local_affine_branch r x.2
  have hc : r.finiteDomain ⊆ ⋃ x : r.finiteDomain, (b x).domain := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hx _⟩
  obtain ⟨I, hI, hcov⟩ := (HereditarilyLindelofSpace.isLindelof r.finiteDomain).elim_countable_subcover
    (fun x => (b x).domain) (fun x => (b x).isOpen) hc
  refine ⟨b '' I, hI.image _, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨hsub x, he x⟩
  · intro z hz
    obtain ⟨x, hxi, hzx⟩ := mem_iUnion₂.mp (hcov hz)
    exact ⟨b x, ⟨x, hxi, rfl⟩, hzx⟩

theorem Setting.projective_envelope_from_analytic_cover {S T ι : Type*} [Countable ι]
    (K : Setting S T) (r : ι → ProjectiveBranch) {X : Set Point}
    (hres : (Subtype.val : K.U → Point) ⁻¹' X ∈ residual K.U)
    (hcov : ∀ x ∈ K.U ∩ X, ∃ i, coords.symm x ∈ (r i).domain ∧
      ∃ y ∈ K.D', (r i).map (coords.symm x) = affinePoint y ∧ K.F x = K.π' y) :
    ∃ P : Set Matrix3, P.Countable ∧
      ∀ a ∈ K.U, ∃ A ∈ P, ∃ y ∈ K.D', ActsAt A a y ∧ K.F a = K.π' y := by
  classical
  choose C hc hgraph hcover using fun i => (r i).countable_affine_refinement
  let : ∀ i, Countable (C i) := fun i => hc i
  let b (j : Σ i, C i) := j.2.1
  have hbranches : K.U ∩ X ⊆ ⋃ j, K.agree X (b j) := by
    intro x hx
    obtain ⟨i, hdi, y, hy, he, hF⟩ := hcov x hx
    obtain ⟨c, hci, hxc⟩ := hcover i (coords.symm x) ⟨hdi, y, he⟩
    have hpt : c.atPoint x = y := affinePoint_injective (((hgraph i c hci).2 _ hxc).symm.trans he)
    exact mem_iUnion.mpr ⟨⟨i, ⟨c, hci⟩⟩, hx, hxc, hpt.symm ▸ hy, hpt.symm ▸ hF⟩
  obtain ⟨P, hP, _, hall⟩ := K.projective_envelope b hres hbranches
  exact ⟨P, hP, hall⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope
