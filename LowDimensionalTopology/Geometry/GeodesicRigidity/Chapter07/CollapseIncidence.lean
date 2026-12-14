module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.ModelEnvelope
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # The polynomial incidence of two pencils in the Klein chart -/

@[expose] public section
noncomputable section

open Set Function Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Collapse

open AnalyticZeroLines Envelope

abbrev imageColumn (A : Matrix3) (x : Point) := A.val.mulVec (lift x)
def Proportional (u v : Column) : Prop := ∃ t : ℝ, t ≠ 0 ∧ u = t • v

theorem Proportional.symm {u v : Column} (h : Proportional u v) : Proportional v u := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t⁻¹, inv_ne_zero ht, by rw [he, smul_smul, inv_mul_cancel₀ ht, one_smul]⟩

theorem Proportional.trans {u v w : Column} (h : Proportional u v) (h' : Proportional v w) :
    Proportional u w := by
  obtain ⟨s, hs, he⟩ := h
  obtain ⟨t, ht, he'⟩ := h'
  exact ⟨s*t, mul_ne_zero hs ht, by rw [he, he', smul_smul]⟩

theorem Proportional.mulVec (A : Matrix3) {u v : Column} (h : Proportional u v) :
    Proportional (A.val.mulVec u) (A.val.mulVec v) := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, ht, by rw [he, Matrix.mulVec_smul]⟩

theorem column_mul (A B : Matrix3) (v : Column) :
    (A*B).val.mulVec v = A.val.mulVec (B.val.mulVec v) := (Matrix.mulVec_mulVec v _ _).symm

theorem column_cancel (A : Matrix3) (v : Column) : A.val.mulVec (A⁻¹.val.mulVec v) = v := by
  rw [← column_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem column_ne_zero (A : Matrix3) (p : Point) : imageColumn A p ≠ 0 := by
  intro h
  have hn : lift p = 0 := Matrix.mulVec_injective_of_isUnit A.isUnit
    (h.trans (Matrix.mulVec_zero _).symm)
  exact one_ne_zero (show (1 : ℝ) = 0 from congrFun hn 2)

theorem proportional_of_minors {u v : Column} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ i j, u i * v j - u j * v i = 0) : Proportional u v := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! he
    exact hv (funext he)
  have hmul (i) := sub_eq_zero.mp (h i j)
  have huj : u j ≠ 0 := by
    intro he
    apply hu
    funext i
    exact (mul_eq_zero.mp (show u i * v j = 0 by rw [hmul i, he, zero_mul])).resolve_right hj
  refine ⟨u j / v j, div_ne_zero huj hj, ?_⟩
  funext i
  change u i = (u j / v j) * v i
  field_simp [hj]
  linear_combination h i j

theorem minors_of_proportional {u v : Column} (h : Proportional u v) (i j : Fin 3) :
    u i * v j - u j * v i = 0 := by
  obtain ⟨t, _, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem analytic_column (A : Matrix3) (p : Point) (i : Fin 3) :
    AnalyticAt ℝ (fun q => imageColumn A q i) p := by
  have hl : AnalyticAt ℝ lift p := by
    apply analyticAt_pi_iff.mpr
    intro j
    fin_cases j
    · exact analyticAt_fst
    · exact analyticAt_snd
    · exact analyticAt_const
  let F : Column →L[ℝ] Column := ⟨A.val.mulVecLin, A.val.mulVecLin.continuous_of_finiteDimensional⟩
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt _).comp
    ((F.analyticAt _).comp hl)

theorem meagre_analytic_zeros {g : Point → ℝ} (ha : ∀ x, AnalyticAt ℝ g x)
    (hn : ¬ ∀ x, g x = 0) : IsMeagre {x | g x = 0} := by
  have hc : IsClosed {x | g x = 0} :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt) continuous_const
  apply IsNowhereDense.isMeagre
  apply hc.isNowhereDense_iff.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  apply hn
  have hzero : g =ᶠ[𝓝 p] 0 := mem_interior_iff_mem_nhds.mp hp
  have hag : AnalyticOnNhd ℝ g univ := fun x _ => ha x
  exact fun x => hag.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ p) hzero (mem_univ x)

def GloballyProportional (A B : Matrix3) : Prop :=
  ∀ x : Point, Proportional (imageColumn A x) (imageColumn B x)

theorem meagre_coincidences {A B : Matrix3} (hn : ¬ GloballyProportional A B) :
    IsMeagre {x | Proportional (imageColumn A x) (imageColumn B x)} := by
  classical
  let g (i j : Fin 3) (p : Point) := imageColumn A p i * imageColumn B p j -
    imageColumn A p j * imageColumn B p i
  obtain ⟨i, j, h⟩ : ∃ i j, ¬ ∀ x, g i j x = 0 := by
    by_contra! he
    exact hn fun x => proportional_of_minors (column_ne_zero _ _) (column_ne_zero _ _) (fun i j => he i j x)
  have ha (x) : AnalyticAt ℝ (g i j) x := ((analytic_column A x i).mul (analytic_column B x j)).sub
    ((analytic_column A x j).mul (analytic_column B x i))
  exact (meagre_analytic_zeros ha h).mono fun _ hp => minors_of_proportional hp i j

theorem meagre_line (L : AffineLine) : IsMeagre (line L) := by
  apply (meagre_analytic_zeros (analytic_incident L) ?_).mono (fun p hp => (mem_line_iff L p).mp hp)
  intro h
  cases L with
  | inl c =>
    have he := h (c+1, 0)
    change c + 1 - c * 1 = 0 at he
    linarith
  | inr v =>
    have he := h (0, v.2+1)
    change v.2+1 - v.1 * 0 - v.2 * 1 = 0 at he
    linarith

def incidence (a p : Point) (v : Column) : ℝ :=
  (p.1-a.1) * (v 1-a.2*v 2) - (p.2-a.2) * (v 0-a.1*v 2)

theorem incidence_zero_of_on_line {L : AffineLine} {a p : Point} {v : Column}
    (ha : a ∈ line L) (hp : p ∈ line L) (hv : incidentForm L v = 0) : incidence a p v = 0 := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hp
  cases L with
  | inl c =>
    change v 0 - c * v 2 = 0 at hv
    change (c-c) * _ - (t-s) * (v 0-c*v 2) = 0
    rw [hv, sub_self, zero_mul, mul_zero, sub_zero]
  | inr w =>
    change v 1 - w.1 * v 0 - w.2 * v 2 = 0 at hv
    change (t-s) * (v 1-(w.1*s+w.2)*v 2) - ((w.1*t+w.2)-(w.1*s+w.2))*(v 0-s*v 2) = 0
    linear_combination (t-s) * hv

theorem analytic_incidence (a : Point) (C : Matrix3) (p : Point) :
    AnalyticAt ℝ (fun q => incidence a q (imageColumn C q)) p :=
  ((analyticAt_fst.sub analyticAt_const).mul
    ((analytic_column C p 1).sub (analyticAt_const.mul (analytic_column C p 2)))).sub
  ((analyticAt_snd.sub analyticAt_const).mul
    ((analytic_column C p 0).sub (analyticAt_const.mul (analytic_column C p 2))))

private theorem opposite_columns (C : Matrix3) (a d : Point) :
    imageColumn C (a+d) + imageColumn C (a-d) = (2 : ℝ) • imageColumn C a := by
  have h : lift (a+d) + lift (a-d) = (2 : ℝ) • lift a := by
    funext i
    fin_cases i
    · change (a.1+d.1)+(a.1-d.1) = 2*a.1
      ring
    · change (a.2+d.2)+(a.2-d.2) = 2*a.2
      ring
    · change (1:ℝ)+1=2*1
      norm_num
  exact (Matrix.mulVec_add _ _ _).symm.trans ((congrArg C.val.mulVec h).trans (Matrix.mulVec_smul _ _ _))

theorem fixes_center_of_incidence {a : Point} {C : Matrix3}
    (h : ∀ p, incidence a p (imageColumn C p) = 0) : Proportional (imageColumn C a) (lift a) := by
  have coord (i : Fin 2) : imageColumn C a (if i = 0 then 0 else 1) =
      (if i = 0 then a.1 else a.2) * imageColumn C a 2 := by
    fin_cases i
    · let d : Point := (0,1)
      have hp := h (a+d)
      have hm := h (a-d)
      have hs := opposite_columns C a d
      have h₀ := congrFun hs 0
      have h₂ := congrFun hs 2
      change (a.1+0-a.1)*_-(a.2+1-a.2)*(imageColumn C (a+d) 0-a.1*imageColumn C (a+d) 2)=0 at hp
      change (a.1-0-a.1)*_-(a.2-1-a.2)*(imageColumn C (a-d) 0-a.1*imageColumn C (a-d) 2)=0 at hm
      change imageColumn C (a+d) 0 + imageColumn C (a-d) 0 = 2 * imageColumn C a 0 at h₀
      change imageColumn C (a+d) 2 + imageColumn C (a-d) 2 = 2 * imageColumn C a 2 at h₂
      change imageColumn C a 0 = a.1 * imageColumn C a 2
      linear_combination (-hp+hm-h₀+a.1*h₂)/2
    · let d : Point := (1,0)
      have hp := h (a+d)
      have hm := h (a-d)
      have hs := opposite_columns C a d
      have h₁ := congrFun hs 1
      have h₂ := congrFun hs 2
      change (a.1+1-a.1)*(imageColumn C (a+d) 1-a.2*imageColumn C (a+d) 2)-(a.2+0-a.2)*_=0 at hp
      change (a.1-1-a.1)*(imageColumn C (a-d) 1-a.2*imageColumn C (a-d) 2)-(a.2-0-a.2)*_=0 at hm
      change imageColumn C (a+d) 1 + imageColumn C (a-d) 1 = 2 * imageColumn C a 1 at h₁
      change imageColumn C (a+d) 2 + imageColumn C (a-d) 2 = 2 * imageColumn C a 2 at h₂
      change imageColumn C a 1 = a.2 * imageColumn C a 2
      linear_combination (hp-hm-h₁+a.2*h₂)/2
  have h₀ : imageColumn C a 0 = a.1 * imageColumn C a 2 := coord 0
  have h₁ : imageColumn C a 1 = a.2 * imageColumn C a 2 := coord 1
  have he : imageColumn C a = imageColumn C a 2 • lift a := by
    funext i
    fin_cases i
    · exact h₀.trans (mul_comm _ _)
    · exact h₁.trans (mul_comm _ _)
    · exact (mul_one _).symm
  refine ⟨imageColumn C a 2, ?_, he⟩
  intro hz
  exact column_ne_zero C a (he.trans (by rw [hz, zero_smul]))

theorem coincidence_of_full_pencil {a : Point} {A B : Matrix3}
    (h : ∀ p, incidence a p (imageColumn (B⁻¹*A) p) = 0) :
    Proportional (imageColumn A a) (imageColumn B a) := by
  have hp := (fixes_center_of_incidence h).mulVec B
  change Proportional (B.val.mulVec ((B⁻¹*A).val.mulVec (lift a))) _ at hp
  simpa only [column_mul, column_cancel] using hp

end LowDimensionalTopology.Geometry.GeodesicRigidity.Collapse
