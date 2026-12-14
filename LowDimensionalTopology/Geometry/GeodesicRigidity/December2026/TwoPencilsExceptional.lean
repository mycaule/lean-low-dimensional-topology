module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.TwoPencilsCoordinates

/-! # The three exceptional centers for a nonprojective pair of pencils -/

@[expose] public section
noncomputable section

open Set Matrix

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Envelope Collapse AnalyticZeroLines

theorem incidentForm_ne (K : AffineLine) : incidentForm K ≠ 0 := by
  intro he
  cases K with
  | inl c =>
    have h := LinearMap.congr_fun he (![1,0,0] : Column)
    change 1-c*0 = 0 at h
    norm_num at h
  | inr v =>
    have h := LinearMap.congr_fun he (![0,1,0] : Column)
    change 1-v.1*0-v.2*0 = 0 at h
    norm_num at h

theorem pullback_form_ne (K : AffineLine) (U : Matrix3) :
    (incidentForm K).comp U.val.mulVecLin ≠ 0 := by
  intro he
  apply incidentForm_ne K
  apply LinearMap.ext
  intro z
  have h := LinearMap.congr_fun he (U⁻¹.val.mulVec z)
  change incidentForm K (U.val.mulVec (U⁻¹.val.mulVec z)) = 0 at h
  change incidentForm K z = 0
  simpa only [column_cancel] using h

theorem perpendicular_pair_kernel (p r : Column) (hc : p ⨯₃ r ≠ 0) (x : Column)
    (hp : p ⬝ᵥ x = 0) (hr : r ⬝ᵥ x = 0) : ∃ t : ℝ, x = t • (p ⨯₃ r) := by
  have hcross : p ⨯₃ r ⨯₃ x = 0 := by
    simp only [cross_cross_eq_smul_sub_smul,hp,hr,zero_smul,sub_self]
  have hli : ¬ LinearIndependent ℝ ![p ⨯₃ r,x] := by
    intro hi
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr hi) hcross
  rw [LinearIndependent.pair_iff' hc,not_forall_not] at hli
  obtain ⟨t,ht⟩ := hli
  exact ⟨t,ht.symm⟩

theorem exceptional_of_independent {N M : Column →ₗ[ℝ] Column} (F : PencilNormalForm N M)
    (a b : Column) (ha : a ≠ 0) (hb : b ≠ 0)
    (hN : ∀ x, N x = 0 ↔ ∃ t : ℝ, x = t • a)
    (hM : ∀ x, M x = 0 ↔ ∃ t : ℝ, x = t • b)
    (hc : formColumn F.p ⨯₃ formColumn F.r ≠ 0) :
    ∃ E : Set Column, E.Finite ∧ E.ncard ≤ 3 ∧ (∀ z ∈ E, z ≠ 0) ∧
      ∀ L K : AffineLine,
        {x : Point | x ∈ line L ∧ ∃ y ∈ line K,
          Proportional (N (lift x) ⨯₃ M (lift x)) (lift y)}.Infinite →
        ∃ z ∈ E, incidentForm L z = 0 := by
  let c := formColumn F.p ⨯₃ formColumn F.r
  let E : Set Column := {a,b,c}
  refine ⟨E, by simp [E], ?_, ?_, ?_⟩
  · have h₁ := Set.ncard_insert_le a ({b,c} : Set Column)
    have h₂ := Set.ncard_insert_le b ({c} : Set Column)
    simp only [ncard_singleton] at h₂
    change (insert a ({b,c} : Set Column)).ncard ≤ 3
    omega
  · intro z hz
    simp only [E,mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · intro L K hS
    let f := (incidentForm K).comp F.target.val.mulVecLin
    let w := formColumn f
    have hw : w ≠ 0 := formColumn_ne (pullback_form_ne K F.target)
    have H (x : Point) (hx : x ∈ line L ∧ ∃ y ∈ line K,
        Proportional (N (lift x) ⨯₃ M (lift x)) (lift y)) :
        w ⬝ᵥ pencilQuadratic F.p F.q F.r F.s (lift x) = 0 := by
      obtain ⟨y,hy,k,hk,hR⟩ := hx.2
      rw [formColumn_apply]
      change incidentForm K (F.target.val.mulVec _) = 0
      simp only [F.identity,hR,map_smul,(mem_line_iff K y).mp hy,smul_zero]
    let T : Set ℝ := {t | w ⬝ᵥ pencilQuadratic F.p F.q F.r F.s
      (lineBase L + t • lineDirection L) = 0}
    have hT : T.Infinite := by
      intro hfin
      apply hS
      apply (hfin.image (linePoint L)).subset
      intro x hx
      obtain ⟨t,ht⟩ := hx.1
      refine ⟨t,?_,ht⟩
      change w ⬝ᵥ pencilQuadratic F.p F.q F.r F.s
        (lineBase L + t • lineDirection L) = 0
      rw [← lift_linePoint,ht]
      exact H x hx
    have he := pencil_line_exception F.p F.q F.r F.s w (lineBase L) (lineDirection L) hw hT
    have center (p q : PencilForm) (z : Column)
        (hk : ∀ x, p x = 0 ∧ q x = 0 → ∃ t : ℝ, x = t • z)
        (hm : pencilMinor p q (lineBase L) (lineDirection L) = 0) :
        incidentForm L z = 0 :=
      minor_incident_center p q (incidentForm L) z (lineBase L) (lineDirection L) hk
        (incident_lineBase L) (incident_lineDirection L) (lineBase_last L)
        (lineDirection_last L) (lineDirection_ne L) hm
    rcases he with he | he | he
    · refine ⟨a,by simp [E],center F.p F.q a ?_ he⟩
      exact fun x hx => (hN x).mp ((F.kernel_left x).mp hx)
    · refine ⟨b,by simp [E],center F.r F.s b ?_ he⟩
      exact fun x hx => (hM x).mp ((F.kernel_right x).mp hx)
    · refine ⟨c,by simp [E],center F.p F.r c ?_ he⟩
      intro x hx
      exact perpendicular_pair_kernel _ _ hc x
        (by rw [formColumn_apply]; exact hx.1) (by rw [formColumn_apply]; exact hx.2)

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
