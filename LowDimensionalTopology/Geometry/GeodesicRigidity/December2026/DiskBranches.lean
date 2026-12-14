module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.DiskIncidence

/-! # Heavy two-pencil branches and their finite incidence obstructions -/

@[expose] public section
noncomputable section

open Set Function
open scoped Matrix

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open AnalyticZeroLines Envelope Collapse

def PencilProjective (N M : Column →ₗ[ℝ] Column) : Prop :=
  ∃ P : Matrix3, ∀ x y : Point,
    Proportional (N (lift x) ⨯₃ M (lift x)) (lift y) → ActsAt P x y

def pencilAgreement {T : Type*} (K : LocalMap T) (N M : Column →ₗ[ℝ] Column) : Set Point :=
  {x ∈ K.U | ∃ y ∈ K.D, Proportional (N (lift x) ⨯₃ M (lift x)) (lift y) ∧ K.F x = K.π y}

variable {T : Type*} (K : LocalMap T)

theorem pencil_agreement_subset {N M : Column →ₗ[ℝ] Column} {P : Matrix3}
    (hP : ∀ x y : Point,
      Proportional (N (lift x) ⨯₃ M (lift x)) (lift y) → ActsAt P x y) :
    pencilAgreement K N M ⊆ K.agrees P := by
  rintro x ⟨hx, y, hy, hxy, hF⟩
  exact ⟨hx, y, hy, hP x y hxy, hF⟩

theorem heavy_pencil_collinear {N M : Column →ₗ[ℝ] Column} {L : AffineLine}
    (hh : Heavy (pencilAgreement K N M) L) :
    ∃ Q : AffineLine,
      {x : Point | x ∈ line L ∧ ∃ y ∈ line Q,
        Proportional (N (lift x) ⨯₃ M (lift x)) (lift y)}.Infinite := by
  classical
  obtain ⟨A, hA⟩ := K.contains L
  obtain ⟨Q, hQc, _, hQ⟩ := K.lifts.lines A
  let : Countable Q := hQc
  let C (q : Q) : Set Point := {x | x ∈ line L ∧ ∃ y ∈ line q.1,
    Proportional (N (lift x) ⨯₃ M (lift x)) (lift y)}
  have hcov : line L ∩ pencilAgreement K N M ⊆ ⋃ q : Q, C q := by
    rintro x ⟨hxL, hxU, y, hy, hxy, hF⟩
    obtain ⟨q, hq, hyq⟩ := hQ y hy (hF ▸ hA x ⟨hxU, hxL⟩)
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hxL, y, hyq, hxy⟩
  obtain ⟨q, hq⟩ := exists_not_countable_inter_of_subset_iUnion hh hcov
  exact ⟨q.1, fun hf => hq (hf.countable.mono inter_subset_right)⟩

theorem pencil_exceptional_columns {N M : Column →ₗ[ℝ] Column}
    (hd : PencilDichotomy N M) :
    ∃ E : Set Column, E.Finite ∧ (∀ z ∈ E, z ≠ 0) ∧
      ∀ L : AffineLine, Heavy (pencilAgreement K N M) L →
        PencilProjective N M ∨ ∃ z ∈ E, incidentForm L z = 0 := by
  rcases hd with hP | ⟨E, hE, _, hn, hbad⟩
  · exact ⟨∅, finite_empty, by simp, fun _ _ => Or.inl hP⟩
  · refine ⟨E, hE, hn, fun L hh => ?_⟩
    obtain ⟨Q, hQ⟩ := heavy_pencil_collinear K hh
    exact Or.inr (hbad L Q hQ)

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
