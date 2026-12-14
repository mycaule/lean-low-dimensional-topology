module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter14.ConnectorIntersection

/-! # The quadratic homogeneous formula and its open nondegenerate domain -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped UpperHalfPlane MatrixGroups Topology LinearAlgebra.Projectivization

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly

open Hyperbolic ArcReturn

def representative (Q : PGL(2, ℝ)) : GL (Fin 2) ℝ := (ProjGenLinGroup.mk_surjective Q).choose

theorem representative_at {Q : PGL(2, ℝ)} {s t : ℝ} (h : Q • (s : OnePoint ℝ) = (t : OnePoint ℝ)) :
    ∃ d : ℝ, d ≠ 0 ∧ (representative Q).val.mulVec (param s) = d • param t := by
  let G := representative Q
  have he : ProjGenLinGroup.mk G = Q := (ProjGenLinGroup.mk_surjective Q).choose_spec
  rw [← he,OnePoint.pglMk_smul,OnePoint.smul_some_eq_ite] at h
  let d := G 1 0 * s + G 1 1
  have hd : d ≠ 0 := by
    intro hz
    rw [ite_eq_left hz] at h
    exact OnePoint.infty_ne_coe _ h
  rw [ite_eq_right hd] at h
  have hn : G 0 0*s + G 0 1 = d*t :=
    ((div_eq_iff hd).mp (OnePoint.coe_injective h)).trans (mul_comm t d)
  refine ⟨d,hd,?_⟩
  funext i
  fin_cases i
  · simpa [mulVec,dotProduct,Fin.sum_univ_two,param] using hn
  · simp [mulVec,dotProduct,Fin.sum_univ_two,param,d,G]

def endpointMap {L M : HalfPlaneLine} (c : NativeLineChart L) (e : NativeLineChart M) (read : Plane →ₗ[ℝ] Line)
    (a : ℍ) (g : SL(2, ℝ)) (Q : PGL(2, ℝ)) : Plane →ₗ[ℝ] Plane :=
  (movedEmbed e g).comp ((representative Q).val.mulVecLin.comp (read.comp (sourceColumn c a)))

theorem endpointMap_at {L M : HalfPlaneLine} (c : NativeLineChart L) (e : NativeLineChart M) (read : Plane →ₗ[ℝ] Line)
    (a : ℍ) (g : SL(2, ℝ)) {Q : PGL(2, ℝ)} {z u w : ℍ}
    {D : Set ℂ} (hD : D ⊆ ball 0 1) (hv : sourceColumn c a (pointColumn z) ∈ finiteOver D)
    (hu : u = nativePoint (sourceColumn c a (pointColumn z))) {p : ℝ}
    (hread : ∃ k : ℝ, k ≠ 0 ∧ read (pointColumn u) = k • param p) (hw : w ∈ M.carrier)
    (hq : Q • (p : OnePoint ℝ) = (e.coord w : OnePoint ℝ)) :
    Collapse.Proportional (endpointMap c e read a g Q (pointColumn z)) (pointColumn (g • w)) := by
  let v := sourceColumn c a (pointColumn z)
  have hel : v = v 2 • pointColumn u := hu.symm ▸ finite_column hD hv
  obtain ⟨s,hs,he⟩ := representative_at hq
  obtain ⟨t,ht,hg⟩ := movedEmbed_at e g w hw
  obtain ⟨k,hk,hcol⟩ := hread
  refine ⟨v 2 * (k * (s*t)),mul_ne_zero hv.1 (mul_ne_zero hk (mul_ne_zero hs ht)),?_⟩
  let F := (movedEmbed e g).comp ((representative Q).val.mulVecLin.comp read)
  change F v = _
  calc
    F v = F (v 2 • pointColumn u) := congrArg F hel
    _ = v 2 • (k • (s • (t • pointColumn (g • w)))) := by
      simp only [F,LinearMap.comp_apply,map_smul]
      rw [hcol,map_smul,map_smul,Matrix.mulVecLin_apply,he,map_smul,hg]
    _ = _ := by simp only [smul_smul]

abbrev rawEndpoint (C : Plane →ₗ[ℝ] Plane) (x : Envelope.Vec) : Plane := C (ZeroCurvature.affineLift x)
abbrev normal (a : ℍ) (C : Plane →ₗ[ℝ] Plane) (x : Envelope.Vec) := pointColumn a ⨯₃ rawEndpoint C x
abbrev meet (a b : ℍ) (C D : Plane →ₗ[ℝ] Plane) (x : Envelope.Vec) := normal a C x ⨯₃ normal b D x

private theorem analytic_rawEndpoint (C : Plane →ₗ[ℝ] Plane) (x : Envelope.Vec) :
    AnalyticAt ℝ (rawEndpoint C) x := by
  let F : Plane →L[ℝ] Plane := ⟨C,C.continuous_of_finiteDimensional⟩
  apply (F.analyticAt _).comp
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt _
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt _
  · exact analyticAt_const

private theorem analytic_normal (a : ℍ) (C : Plane →ₗ[ℝ] Plane) (x : Envelope.Vec) :
    AnalyticAt ℝ (normal a C) x := by
  let F : Plane →L[ℝ] Plane := ⟨crossProduct (pointColumn a),
    (crossProduct (pointColumn a)).continuous_of_finiteDimensional⟩
  exact (F.analyticAt _).comp (analytic_rawEndpoint C x)

private theorem analytic_meet (a b : ℍ) (C D : Plane →ₗ[ℝ] Plane) (x : Envelope.Vec) :
    AnalyticAt ℝ (meet a b C D) x := by
  have component {u : Envelope.Vec → Plane} (h : AnalyticAt ℝ u x) (i : Fin 3) :
      AnalyticAt ℝ (fun v => u v i) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt _).comp h
  have h₁ := component (analytic_normal a C x)
  have h₂ := component (analytic_normal b D x)
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact ((h₁ 1).mul (h₂ 2)).sub ((h₁ 2).mul (h₂ 1))
  · exact ((h₁ 2).mul (h₂ 0)).sub ((h₁ 0).mul (h₂ 2))
  · exact ((h₁ 0).mul (h₂ 1)).sub ((h₁ 1).mul (h₂ 0))

def valid (a b : ℍ) (C D : Plane →ₗ[ℝ] Plane) : Set Envelope.Vec :=
  {x | rawEndpoint C x ∈ finiteOver (ball 0 1) ∧ rawEndpoint D x ∈ finiteOver (ball 0 1) ∧
    normal a C x ≠ 0 ∧ normal b D x ≠ 0 ∧ meet a b C D x ∈ finiteOver (ball 0 1)}

theorem isOpen_valid (a b : ℍ) (C D : Plane →ₗ[ℝ] Plane) : IsOpen (valid a b C D) := by
  have openEnd (C : Plane →ₗ[ℝ] Plane) : IsOpen (rawEndpoint C ⁻¹' finiteOver (ball 0 1)) :=
    (isOpen_finiteOver Metric.isOpen_ball).preimage
    (continuous_iff_continuousAt.mpr fun x => (analytic_rawEndpoint C x).continuousAt)
  have openNormal (a : ℍ) (C : Plane →ₗ[ℝ] Plane) : IsOpen {x | normal a C x ≠ 0} := isOpen_ne_fun
    (continuous_iff_continuousAt.mpr fun x => (analytic_normal a C x).continuousAt) continuous_const
  exact (openEnd C).inter ((openEnd D).inter ((openNormal a C).inter ((openNormal b D).inter
    ((isOpen_finiteOver Metric.isOpen_ball).preimage
      (continuous_iff_continuousAt.mpr fun x => (analytic_meet a b C D x).continuousAt)))))

def branch (a b : ℍ) (C D : Plane →ₗ[ℝ] Plane) : Envelope.ProjectiveBranch where
  domain := valid a b C D
  isOpen := isOpen_valid a b C D
  map := fun x => if h : meet a b C D x ≠ 0 then Projectivization.mk ℝ (meet a b C D x) h
    else Envelope.affinePoint (0,0)
  analytic := by
    intro x hx
    refine ⟨meet a b C D,analytic_meet a b C D x,?_⟩
    filter_upwards [(isOpen_valid a b C D).mem_nhds hx] with y hy
    have hn : meet a b C D y ≠ 0 := fun he => hy.2.2.2.2.1 (congrFun he 2)
    exact ⟨hn,dite_eq_left hn⟩

theorem branch_realized {a b v w t : ℍ} {C D : Plane →ₗ[ℝ] Plane} {x : Envelope.Vec}
    (hC : Collapse.Proportional (rawEndpoint C x) (pointColumn v))
    (hD : Collapse.Proportional (rawEndpoint D x) (pointColumn w))
    (h : Collapse.Proportional ((pointColumn a ⨯₃ pointColumn v) ⨯₃ (pointColumn b ⨯₃ pointColumn w))
      (pointColumn t)) :
    x ∈ (branch a b C D).domain ∧ (branch a b C D).map x = Envelope.affinePoint (Envelope.kleinPoint t) := by
  have hfin {u : Plane} {p : ℍ} (hu : Collapse.Proportional u (pointColumn p)) : u ∈ finiteOver (ball 0 1) := by
    obtain ⟨k,hk,rfl⟩ := hu
    exact finiteOver_smul (finiteOver_lift (range_halfPlaneKleinCoordinate ▸ mem_range_self p)) hk
  obtain ⟨r,hr,he⟩ := hC
  obtain ⟨s,hs,he'⟩ := hD
  obtain ⟨d,hd,h⟩ := h
  have hmeet : meet a b C D x = (r*(s*d)) • pointColumn t := by
    change crossProduct (crossProduct _ (rawEndpoint C x)) (crossProduct _ (rawEndpoint D x)) = _
    simp only [he,he',map_smul,LinearMap.smul_apply,h,smul_smul]
    rw [mul_left_comm s r d]
  have hsv := mul_ne_zero hr (mul_ne_zero hs hd)
  have hfinite := hfin (show Collapse.Proportional (meet a b C D x) (pointColumn t) from ⟨_,hsv,hmeet⟩)
  have hn : meet a b C D x ≠ 0 := fun h0 => hfinite.1 (congrFun h0 2)
  have h₁ : normal a C x ≠ 0 := by
    intro h0
    exact hn (by change crossProduct (normal a C x) _ = 0; rw [h0,map_zero,LinearMap.zero_apply])
  have h₂ : normal b D x ≠ 0 := by
    intro h0
    exact hn (by change crossProduct _ (normal b D x) = 0; rw [h0,map_zero])
  refine ⟨⟨hfin ⟨r,hr,he⟩,hfin ⟨s,hs,he'⟩,h₁,h₂,hfinite⟩, ?_⟩
  change (if h : meet a b C D x ≠ 0 then _ else _) = _
  rw [dite_eq_left hn]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨_,hmeet.symm⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly
