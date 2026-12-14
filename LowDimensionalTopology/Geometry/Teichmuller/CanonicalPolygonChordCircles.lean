/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.GeometricPolygonDeckMarking
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Convex.PathConnected

/-! An actual straight chord of the closed disc descends to an embedded circle
when its distinct endpoints are polygon vertices. Its orientation is the
orientation of the supplied path between those vertices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

open HandlePresentation
open LowDimensionalTopology.Geometry.Teichmuller

private theorem path_toCircle_not_nullhomotopic
    {Y : Type} [TopologicalSpace Y] {y : Y} (p : Path y y)
    (hp : pathClass p ≠ 1) : ¬ p.toCircle.Nullhomotopic := by
  rintro ⟨z, ⟨H⟩⟩
  let a := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)
  have hc : FundamentalGroup.map (ContinuousMap.const Circle z) 1 a = 1 := by
    rw [TauCeti.FundamentalGroup.map_fromPath]
    rfl
  have he := H.fundamentalGroupMulEquivOfPath_evalAt_map 1 a
  have hm : FundamentalGroup.map p.toCircle 1 a = 1 := by
    apply (FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt 1)).injective
    exact (he.trans hc).trans (map_one _).symm
  have hn : (Circle.expLoop.map p.toCircle.continuous).Homotopic
      (Path.refl (p.toCircle 1)) := by
    apply (FundamentalGroup.mapOfEq_fromPath_eq_one_iff p.toCircle rfl
      Circle.expLoop).mp
    simpa only [FundamentalGroup.mapOfEq_rfl] using hm
  have hn' := hn.pathCast p.toCircle_one.symm p.toCircle_one.symm
  have heq : (Circle.expLoop.map p.toCircle.continuous).cast
      p.toCircle_one.symm p.toCircle_one.symm = p := by
    ext t
    simpa only [Path.cast_coe, Path.map_coe, Function.comp_apply,
      Circle.expLoop_apply] using p.toCircle_exp t
  rw [heq] at hn'
  have hrefl : (Path.refl (p.toCircle 1)).cast
      p.toCircle_one.symm p.toCircle_one.symm = Path.refl y := by
    ext t
    exact p.toCircle_one
  rw [hrefl] at hn'
  apply hp
  exact congrArg FundamentalGroup.fromPath (Quotient.sound hn')

/-- The actual straight chord, with all its points retained in the closed disc. -/
def polygonDiscChord (x y : Disc) : Path x y where
  toFun t := ⟨(1 - (t : ℝ)) • x.val + (t : ℝ) • y.val,
    (convex_closedBall (0 : ℂ) 1) x.property y.property
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

private theorem polygonDiscChord_injective {x y : Disc} (hne : x ≠ y) :
    Function.Injective (polygonDiscChord x y) := by
  intro s t h
  have hh : (1 - (s : ℝ)) • x.val + (s : ℝ) • y.val =
      (1 - (t : ℝ)) • x.val + (t : ℝ) • y.val :=
    congrArg (fun z : Disc => z.val) h
  apply (Path.segment_injective_of_ne (show x.val ≠ y.val from
    fun h => hne (Subtype.ext h)))
  simpa only [Path.segment_apply, AffineMap.lineMap_apply_module] using hh

private theorem polygonDiscChord_interior {x y : Disc} (hne : x ≠ y)
    (t : I) (ht : t ≠ 0 ∧ t ≠ 1) :
    ‖(polygonDiscChord x y t).val‖ < 1 := by
  apply norm_combo_lt_of_ne
    (mem_closedBall_zero_iff.mp x.property) (mem_closedBall_zero_iff.mp y.property)
    (fun h => hne (Subtype.ext h))
  · have h : (t : ℝ) ≠ 1 := fun h => ht.2 (Subtype.ext h)
    exact sub_pos.mpr (lt_of_le_of_ne t.property.2 h)
  · have h : (t : ℝ) ≠ 0 := fun h => ht.1 (Subtype.ext h)
    exact lt_of_le_of_ne t.property.1 h.symm
  · ring

/-- Project a path whose two endpoints are actual polygon vertices to a based loop. -/
def polygonVertexPath {g : ℕ} {x y : Disc} (p : Path x y)
    (hx : projection g x = (boundaryBase g).val)
    (hy : projection g y = (boundaryBase g).val) :
    Path (boundaryBase g).val (boundaryBase g).val :=
  (p.map (projection_continuous g)).cast hx.symm hy.symm

private theorem polygonChord_toCircle_injective {g : ℕ} {x y : Disc}
    (hne : x ≠ y)
    (hx : projection g x = (boundaryBase g).val)
    (hy : projection g y = (boundaryBase g).val) :
    Function.Injective (polygonVertexPath (polygonDiscChord x y) hx hy).toCircle := by
  intro z w he
  obtain ⟨s, rfl⟩ := TauCeti.unitToCircle_surjective z
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective w
  simp only [Path.toCircle_unitToCircle] at he
  change projection g (polygonDiscChord x y s) =
    projection g (polygonDiscChord x y t) at he
  by_cases hs : s = 0 ∨ s = 1
  · by_cases ht : t = 0 ∨ t = 1
    · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
    · have ht' := polygonDiscChord_interior hne t (not_or.mp ht)
      have hs' : polygonDiscChord x y s = polygonDiscChord x y t :=
        HandleCW.quotient_interior_fiber_singleton ht' he
      have hst := polygonDiscChord_injective hne hs'
      exact congrArg TauCeti.unitToCircle hst
  · have hs' := polygonDiscChord_interior hne s (not_or.mp hs)
    have ht' : polygonDiscChord x y t = polygonDiscChord x y s :=
      HandleCW.quotient_interior_fiber_singleton hs' he.symm
    exact congrArg TauCeti.unitToCircle (polygonDiscChord_injective hne ht').symm

/-- Every nontrivial projected path between distinct vertices has an actual
essential embedded circle in precisely its oriented free homotopy class. -/
theorem exists_essentialSimpleCircle_of_polygonVertexPath
    {g : ℕ} {x y : Disc} (p : Path x y) (hne : x ≠ y)
    (hx : projection g x = (boundaryBase g).val)
    (hy : projection g y = (boundaryBase g).val)
    (hp : pathClass (polygonVertexPath p hx hy) ≠ 1) :
    ∃ c : EssentialSimpleCircle (PolygonQuotient g),
      LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val)
        ⟨(boundaryBase g).val, polygonVertexPath p hx hy⟩ := by
  let q := polygonVertexPath (polygonDiscChord x y) hx hy
  let : ContractibleSpace Disc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have h := (SimplyConnectedSpace.paths_homotopic (polygonDiscChord x y) p).map
    (⟨projection g, projection_continuous g⟩ : C(Disc, PolygonQuotient g))
  have hq : q.Homotopic (polygonVertexPath p hx hy) :=
    h.pathCast hx.symm hy.symm
  have hqclass : pathClass q ≠ 1 := by
    intro he
    apply hp
    exact (congrArg FundamentalGroup.fromPath (Quotient.sound hq)).symm.trans he
  let c : EssentialSimpleCircle (PolygonQuotient g) :=
    ⟨q.toCircle, polygonChord_toCircle_injective hne hx hy,
      path_toCircle_not_nullhomotopic q hqclass⟩
  have hc : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val)
      ⟨(boundaryBase g).val, q⟩ := by
    apply LiZhongQC.s30b_fh_of_eq
    intro t
    change q.toCircle (Circle.expLoop t) = q t
    rw [Circle.expLoop_apply]
    exact q.toCircle_exp t
  obtain ⟨H⟩ := hq
  refine ⟨c, LiZhongQC.s30b_fh_trans hc ?_⟩
  exact ⟨H.toContinuousMap, H.apply_zero, H.apply_one,
    fun s => (H.source s).trans (H.target s).symm⟩

end LowDimensionalTopology.Geometry.Surfaces
