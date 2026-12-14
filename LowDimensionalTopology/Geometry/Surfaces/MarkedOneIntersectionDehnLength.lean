module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDirectionalDehnPowers
public import LowDimensionalTopology.Geometry.Surfaces.Topology.DehnAnnulusCoreStraightening
public import LowDimensionalTopology.Geometry.Surfaces.GeometricIntersectionHomeomorph
public import LowDimensionalTopology.Geometry.Surfaces.ClosedCurveIntersectionGeometry

/-! The true one-intersection twist inequality holds on every actual marked
target, for the same two fixed original Dehn twist coordinate classes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A fixed original annular twist gives a uniform marked-length inequality
whenever the core and the second simple class intersect once or twice. -/
theorem markedLengthSpectrum_mul_le_each_dehn_pow_of_small_intersection
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (c d : EssentialSimpleCircle X)
    (hi : geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 1 ∨
      geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 2)
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => A (z, a)) = range c.val)
    {k : ℕ} (hk : 0 < k) (t : TeichmullerSpace.{0,0} R) :
    let T := (dehnAmbientHomeomorph A hA hAo) ^ k
    ((k : ℝ) * (markedLengthSpectrum R hg hR t c.freeClass : ℝ) ≤
      (markedLengthSpectrum R hg hR t d.freeClass : ℝ) +
        (markedLengthSpectrum R hg hR t (essentialSimpleFreeClassEquiv T d.freeClass) : ℝ)) ∧
    ((k : ℝ) * (markedLengthSpectrum R hg hR t c.freeClass : ℝ) ≤
      (markedLengthSpectrum R hg hR t d.freeClass : ℝ) +
        (markedLengthSpectrum R hg hR t (essentialSimpleFreeClassEquiv T.symm d.freeClass) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Quotient.exists_rep t
  let e := m.marking.toHomeomorph
  have hS : m.surface.HasGenus g := by
    obtain ⟨u⟩ := hR
    exact ⟨e.symm.trans u⟩
  let := m.surface.compactSpace
  let := m.surface.t2Space
  let M := m.geodesicLengthModel R hg hR
  let c' := c.mapHomeomorph e
  let d' := d.mapHomeomorph e
  obtain ⟨q, hqfree, hq⟩ := simpleClosedGeodesicRepresentatives m.surface g M hg hS c'
  obtain ⟨r, hrfree, hr⟩ := simpleClosedGeodesicRepresentatives m.surface g M hg hS d'
  obtain ⟨cq, _hcqparam, hcq, hcqfree⟩ := q.exists_essentialSimpleCircle_parameter hq
  obtain ⟨dr, _hdrparam, hdr, hdrfree⟩ := r.exists_essentialSimpleCircle_parameter hr
  have hclassq : cq.freeClass = c'.freeClass :=
    (cq.freeClass_eq_iff c').mpr (Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff _ _).mp
      (LiZhongQC.s30b_fh_trans hcqfree (LiZhongQC.s30b_fh_symm hqfree))))
  have hclassr : dr.freeClass = d'.freeClass :=
    (dr.freeClass_eq_iff d').mpr (Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff _ _).mp
      (LiZhongQC.s30b_fh_trans hdrfree (LiZhongQC.s30b_fh_symm hrfree))))
  let Ae := e ∘ A
  have hAe : Topology.IsClosedEmbedding Ae := e.isClosedEmbedding.comp hA
  have hAeo : IsOpen (Ae '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) := by
    rw [show Ae = e ∘ A from rfl, image_comp]
    exact e.isOpenMap _ hAo
  have hcoree : range (fun z => Ae (z, a)) = range c'.val := by
    change range (e ∘ fun z => A (z, a)) = range (e ∘ c.val)
    rw [range_comp, range_comp, hcore]
  obtain ⟨B, hB, hBo, hcoreB, hTB⟩ := exists_dehn_annulus_straightening
    m.surface hg hS Ae hAe hAeo a c' cq hcoree hclassq.symm
  let T := (dehnAmbientHomeomorph A hA hAo) ^ k
  let Te := (dehnAmbientHomeomorph Ae hAe hAeo) ^ k
  let TB := (dehnAmbientHomeomorph B hB hBo) ^ k
  have hTBk := homotopic_homeomorph_pow hTB k
  have hmap : ContinuousMap.Homotopic
      ((ContinuousMap.ofClass TB).comp (ContinuousMap.ofClass e))
      ((ContinuousMap.ofClass e).comp (ContinuousMap.ofClass T)) := by
    have h := hTBk.comp (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass e))
    have hright : (ContinuousMap.ofClass Te).comp (ContinuousMap.ofClass e) =
        (ContinuousMap.ofClass e).comp (ContinuousMap.ofClass T) :=
      ContinuousMap.ext (homeomorph_pow_naturality
        (dehnAmbientHomeomorph A hA hAo) (dehnAmbientHomeomorph Ae hAe hAeo) e
        (dehnAmbientHomeomorph_comp_homeomorph A hA hAo e hAe hAeo) k)
    rwa [hright] at h
  have hmapinv : ContinuousMap.Homotopic
      ((ContinuousMap.ofClass TB.symm).comp (ContinuousMap.ofClass e))
      ((ContinuousMap.ofClass e).comp (ContinuousMap.ofClass T.symm)) := by
    have h := (homotopic_homeomorph_symm hTBk).comp
      (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass e))
    have hright : (ContinuousMap.ofClass Te.symm).comp (ContinuousMap.ofClass e) =
        (ContinuousMap.ofClass e).comp (ContinuousMap.ofClass T.symm) :=
      ContinuousMap.ext (homeomorph_pow_symm_naturality
        (dehnAmbientHomeomorph A hA hAo) (dehnAmbientHomeomorph Ae hAe hAeo) e
        (dehnAmbientHomeomorph_comp_homeomorph A hA hAo e hAe hAeo) k)
    rwa [hright] at h
  let hGeomS := closedCurveIntersectionGeometry m.surface hg hS
  have hiS : geometricIntersectionNumber m.surface hg hS hGeomS cq.freeClass dr.freeClass = 1 ∨
      geometricIntersectionNumber m.surface hg hS hGeomS cq.freeClass dr.freeClass = 2 := by
    rw [hclassq, hclassr]
    change geometricIntersectionNumber m.surface hg hS hGeomS
        (essentialSimpleFreeClassEquiv e c.freeClass) (essentialSimpleFreeClassEquiv e d.freeClass) = 1 ∨
      geometricIntersectionNumber m.surface hg hS hGeomS
        (essentialSimpleFreeClassEquiv e c.freeClass) (essentialSimpleFreeClassEquiv e d.freeClass) = 2
    rw [geometricIntersectionNumber_homeomorph R m.surface hg hR hS hGeom hGeomS e]
    exact hi
  have hbound := q.mul_length_le_each_dehn_pow_of_small_intersection m.surface hg hS hGeomS r hq hr
    cq dr hcq hdr hiS B hB hBo a ha (hcoreB.trans hcq) hk
  have hqval : (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) c.freeClass : ℝ) =
      q.length.toReal := markedLengthSpectrum_mk_eq R hg hR c m M q hqfree
  have hrval : (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) d.freeClass : ℝ) =
      r.length.toReal := markedLengthSpectrum_mk_eq R hg hR d m M r hrfree
  have hTval : (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m)
      (essentialSimpleFreeClassEquiv T d.freeClass) : ℝ) =
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨TB r.toLoop.1, r.toLoop.2.map TB.continuous⟩).toReal := by
    apply markedGeodesicLength_mk_eq_freeLength_of_freelyHomotopic R (Nat.lt_of_succ_le hg) hR
      (circleRepresentativeLoop (d.mapHomeomorph T).val) m M
      ⟨TB r.toLoop.1, r.toLoop.2.map TB.continuous⟩
    exact LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_of_homotopic hmap.symm
      (circleRepresentativeLoop d.val)) (LiZhongQC.s30b_fh_map TB.continuous hrfree)
  have hTinvval : (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m)
      (essentialSimpleFreeClassEquiv T.symm d.freeClass) : ℝ) =
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨TB.symm r.toLoop.1, r.toLoop.2.map TB.symm.continuous⟩).toReal := by
    apply markedGeodesicLength_mk_eq_freeLength_of_freelyHomotopic R (Nat.lt_of_succ_le hg) hR
      (circleRepresentativeLoop (d.mapHomeomorph T.symm).val) m M
      ⟨TB.symm r.toLoop.1, r.toLoop.2.map TB.symm.continuous⟩
    exact LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_of_homotopic hmapinv.symm
      (circleRepresentativeLoop d.val)) (LiZhongQC.s30b_fh_map TB.symm.continuous hrfree)
  change ((k : ℝ) * (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) c.freeClass : ℝ) ≤
    (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) d.freeClass : ℝ) +
      (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m)
        (essentialSimpleFreeClassEquiv T d.freeClass) : ℝ)) ∧
    ((k : ℝ) * (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) c.freeClass : ℝ) ≤
    (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m) d.freeClass : ℝ) +
      (markedLengthSpectrum R hg hR (TeichmullerSpace.mk m)
        (essentialSimpleFreeClassEquiv T.symm d.freeClass) : ℝ))
  rw [hqval, hrval, hTval, hTinvval]
  exact hbound

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A fixed original annular twist gives a uniform marked-length inequality
whenever the core and the second simple class intersect once or twice. -/
theorem markedLengthSpectrum_mul_le_add_max_dehn_pow_of_small_intersection
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (c d : EssentialSimpleCircle X)
    (hi : geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 1 ∨
      geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 2)
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => A (z, a)) = range c.val)
    {k : ℕ} (hk : 0 < k) (t : TeichmullerSpace.{0,0} R) :
    let T := (dehnAmbientHomeomorph A hA hAo) ^ k
    (k : ℝ) * (markedLengthSpectrum R hg hR t c.freeClass : ℝ) ≤
      (markedLengthSpectrum R hg hR t d.freeClass : ℝ) + max
        (markedLengthSpectrum R hg hR t (essentialSimpleFreeClassEquiv T d.freeClass) : ℝ)
        (markedLengthSpectrum R hg hR t (essentialSimpleFreeClassEquiv T.symm d.freeClass) : ℝ) := by
  have h := markedLengthSpectrum_mul_le_each_dehn_pow_of_small_intersection
    R hg hR hGeom c d hi A hA hAo a ha hcore hk t
  exact h.1.trans (add_le_add le_rfl (le_max_left _ _))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A fixed original annular twist gives a uniform marked-length inequality
whenever the core and the second simple class intersect once or twice. -/
theorem markedLengthSpectrum_le_add_max_dehn_of_small_intersection
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (c d : EssentialSimpleCircle X)
    (hi : geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 1 ∨
      geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 2)
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => A (z, a)) = range c.val)
    (t : TeichmullerSpace.{0,0} R) :
    let T := dehnAmbientHomeomorph A hA hAo
    (markedLengthSpectrum R hg hR t c.freeClass : ℝ) ≤
      (markedLengthSpectrum R hg hR t d.freeClass : ℝ) + max
        (markedLengthSpectrum R hg hR t (essentialSimpleFreeClassEquiv T d.freeClass) : ℝ)
        (markedLengthSpectrum R hg hR t (essentialSimpleFreeClassEquiv T.symm d.freeClass) : ℝ) := by
  simpa only [pow_one, Nat.cast_one, one_mul] using
    markedLengthSpectrum_mul_le_add_max_dehn_pow_of_small_intersection
      R hg hR hGeom c d hi A hA hAo a ha hcore (k := 1) (by norm_num) t

/-- The original one-intersection API is retained with its exact signature. -/
theorem markedLengthSpectrum_le_add_max_dehn_of_intersection_one
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (c d : EssentialSimpleCircle X)
    (hi : geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 1)
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => A (z, a)) = range c.val)
    (t : TeichmullerSpace.{0,0} R) :
    let T := dehnAmbientHomeomorph A hA hAo
    (markedLengthSpectrum R hg hR t c.freeClass : ℝ) ≤
      (markedLengthSpectrum R hg hR t d.freeClass : ℝ) + max
        (markedLengthSpectrum R hg hR t (essentialSimpleFreeClassEquiv T d.freeClass) : ℝ)
        (markedLengthSpectrum R hg hR t (essentialSimpleFreeClassEquiv T.symm d.freeClass) : ℝ) :=
  markedLengthSpectrum_le_add_max_dehn_of_small_intersection R hg hR hGeom c d (Or.inl hi)
    A hA hAo a ha hcore t

end LowDimensionalTopology.Geometry.Teichmuller
