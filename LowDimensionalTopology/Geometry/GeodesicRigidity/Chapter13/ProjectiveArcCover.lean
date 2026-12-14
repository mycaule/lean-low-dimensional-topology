module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.GeometricLocalTrace
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.PSLConjugacy
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.RealCoefficientClosure
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter13.PencilParameterRigidity

public section
noncomputable section

open Set Metric
open scoped MatrixGroups Topology OnePoint UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

theorem countable_projective_arc_cover_of_local_pencils {ι : Type*} (F : Subfield ℝ)
    [Countable F] [Countable ι] (X Y : ι → PencilMatrix F) {I : Set ℝ} (h : I → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hI : Ioo (-(2 * ε)) (2 * ε) ⊆ I)
    (hfib : ∀ y, (h ⁻¹' {y}).Countable)
    (hlist : ∀ (a b : I), |(a : ℝ)| < ε → |(b : ℝ)| < ε → ∀ hab : (b : ℝ) + (a : ℝ) ∈ I,
      ∃ i, realizesPencil (X i) (Y i) (h a) (h b) (h ⟨(b : ℝ) + (a : ℝ), hab⟩))
    (hconj : LocalPSLProjectiveConjugacy (fun t ↦ (h t : OnePoint ℝ))) :
    ∃ r > 0, ∃ hrI : Ioo (-r) r ⊆ I, ∃ M : ℕ → PGL(2, ℝ), ∀ t : Ioo (-r) r,
      ∃ n, M n • (t.val : OnePoint ℝ) = (h ⟨t, hrI t.2⟩ : OnePoint ℝ) := by
  let A := algebraicClosure F ℝ
  let : Countable A := real_coefficient_closure_countable F
  let : IsRealClosed A := real_coefficient_closure_isRealClosed F
  let f := algebraMap F A
  let P (i : ι) := f.mapMatrix (X i)
  let Q (i : ι) := f.mapMatrix (Y i)
  have hp (a b : I) (ha : |(a : ℝ)| < ε) (hb : |(b : ℝ)| < ε) (hab : (b : ℝ) + a ∈ I) :
      ∃ i, realizesPencil (P i) (Q i) (h a) (h b) (h ⟨(b : ℝ) + a, hab⟩) := by
    obtain ⟨i, hi⟩ := hlist a b ha hb hab
    exact ⟨i, realizesPencil_extend_real_coefficients F hi⟩
  obtain ⟨B, T, hV, hf, ⟨C, hC, hcoords⟩, _, hrows⟩ :=
    common_group_countable_defect_on_interval P Q h hε hI hfib hp
  have hloc := (hconj.toGL.restrict hV).of_countable_coordinates hC hcoords
  obtain ⟨r, hr, hrV, c, hc, D, hD, haff⟩ :=
    affine_cover_of_common_pencil_coordinates T hf hloc hrows
  let : Countable C := hC.to_subtype
  let : Countable D := hD.to_subtype
  let affine (d : ℝ) := projectivizeMatrix !![c, d; 0, 1] (by simpa [Matrix.det_fin_two] using hc)
  have happ (d x : ℝ) : affine d • (x : OnePoint ℝ) = ((c * x + d : ℝ) : OnePoint ℝ) := by
    simp [affine, projectivizeMatrix, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]
  let L (p : C × D) := p.1.val⁻¹ * affine p.2.val
  let : Inhabited (PGL(2, ℝ)) := ⟨1⟩
  obtain ⟨M, hM⟩ := countable_family_in_sequence L
  refine ⟨r, hr, (fun _ ht ↦ hV (hrV ht)), M, fun t ↦ ?_⟩
  obtain ⟨p, hp, he⟩ := hcoords ⟨t, hrV t.2⟩
  obtain ⟨d, hd, hdt⟩ := haff t
  obtain ⟨n, hn⟩ := hM (⟨p, hp⟩, ⟨d, hd⟩)
  change M n = p⁻¹ * affine d at hn
  exact ⟨n, by rw [hn, mul_smul, happ, ← hdt, he, inv_smul_smul]⟩

namespace ArcReturn

open Hyperbolic Surfaces

theorem GeometricAdditionTrace.projectiveCover {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {R : RiemannSurface X} {R' : RiemannSurface Y}
    {S : HyperbolicSurfaceModel R} {T : HyperbolicSurfaceModel R'} {f : X → Y}
    {L : HalfPlaneLine} {O : Set ℍ} (A : GeometricAdditionTrace S T f L O) :
    ∃ r > 0, ∃ _hrI : Ioo (-r) r ⊆ ball (0 : ℝ) A.radius, ∃ M : ℕ → PGL(2, ℝ),
      ∀ t : Ioo (-r) r, ∃ n,
        M n • (t.val : OnePoint ℝ) = (A.chart.coord (A.lift t) : OnePoint ℝ) := by
  let : Countable A.field := A.field_countable
  let h (t : ball (0 : ℝ) A.radius) := A.chart.coord (A.lift t)
  have hinj : Function.Injective h := fun x y he ↦ Subtype.ext (A.trace_inj x.2 y.2 he)
  have hsub : Ioo (-(2 * A.ε)) (2 * A.ε) ⊆ ball (0 : ℝ) A.radius := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1, A.three_ε, A.ε_pos], by linarith [ht.2, A.three_ε, A.ε_pos]⟩
  apply countable_projective_arc_cover_of_local_pencils A.field A.first A.second h A.ε_pos hsub
    (fun y ↦ (Set.countable_singleton y).preimage hinj) _ A.localPSL
  intro a b ha hb hab
  have ha' : (a : ℝ) ∈ ball (0 : ℝ) A.ε := by
    simpa only [Metric.mem_ball, Real.dist_0_eq_abs] using ha
  have hb' : (b : ℝ) ∈ ball (0 : ℝ) A.ε := by
    simpa only [Metric.mem_ball, Real.dist_0_eq_abs] using hb
  simpa only [h, add_comm (a : ℝ) (b : ℝ)] using A.realizes a ha' b hb'

end ArcReturn

end LowDimensionalTopology.Geometry.GeodesicRigidity
