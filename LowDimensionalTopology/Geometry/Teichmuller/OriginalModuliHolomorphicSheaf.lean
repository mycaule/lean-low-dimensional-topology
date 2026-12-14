module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliTopologyProof

/-! The actual Bers pullback sections form a local predicate and a complex algebra. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
variable (hΓ : LiZhongQC.IsFuchsian Γ) {p : UpperHalfPlane → X}
variable (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "Q" => CompactGenusModuliSpace g
local notation "P" => originalModuliAmbientProjection R hg hgenus hΓ hp

/-- This uses exactly the prescribed zero-extended ambient pullback test. -/
def originalModuliHolomorphicLocalPredicate :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    TopCat.LocalPredicate (fun _ : TopCat.of Q => ℂ) := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  classical
  refine
    { pred := fun {U} f => IsOriginalModuliHolomorphicSection R hg hgenus hΓ hp (U : Set Q) f
      res := ?_
      locality := ?_ }
  · intro U V i f hf z hz hPU
    apply (hf z hz (i.le hPU)).congr
    filter_upwards [(continuousAt_originalModuliAmbientProjection R hg hgenus hΓ hp z hz).eventually
      (U.isOpen.mem_nhds hPU)] with w hw
    change (if h : P w ∈ (V : Set Q) then f ⟨P w, h⟩ else 0) =
      (if h : P w ∈ (U : Set Q) then f ⟨P w, i.le h⟩ else 0)
    split_ifs with hV hU
    all_goals first | rfl | exact (hV (i.le hw)).elim | exact (hU hw).elim
  · intro U f hf z hz hPU
    obtain ⟨V, hPV, i, hV⟩ := hf ⟨P z, hPU⟩
    apply (hV z hz hPV).congr
    filter_upwards [(continuousAt_originalModuliAmbientProjection R hg hgenus hΓ hp z hz).eventually
      (V.isOpen.mem_nhds hPV)] with w hw
    change (if h : P w ∈ (V : Set Q) then f ⟨P w, i.le h⟩ else 0) =
      (if h : P w ∈ (U : Set Q) then f ⟨P w, h⟩ else 0)
    split_ifs with hV hU
    all_goals first | rfl | exact (hV hw).elim | exact (hU (i.le hw)).elim

theorem originalModuliHolomorphicLocalPredicate_pred :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    ∀ (U : TopologicalSpace.Opens (TopCat.of Q)) (f : U → ℂ),
      (originalModuliHolomorphicLocalPredicate R hg hgenus hΓ hp).pred f ↔
        IsOriginalModuliHolomorphicSection R hg hgenus hΓ hp (U : Set Q) f := by
  intro U f
  rfl

theorem isOriginalModuliHolomorphicSection_const
    (U : Set Q)
    (hU : letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus; IsOpen U)
    (c : ℂ) :
    IsOriginalModuliHolomorphicSection R hg hgenus hΓ hp U (fun _ => c) := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  classical
  intro z hz hPU
  apply (analyticAt_const : AnalyticAt ℂ (fun _ : (Fin (3 * g - 3) → ℂ) => c) z).congr
  filter_upwards [(continuousAt_originalModuliAmbientProjection R hg hgenus hΓ hp z hz).eventually
    (hU.mem_nhds hPU)] with w hw
  exact (ite_eq_left hw).symm

/-- The same actual holomorphic sections form a subalgebra on each open set. -/
theorem exists_originalModuliHolomorphicSubalgebra :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    ∀ U : TopologicalSpace.Opens (TopCat.of Q),
      ∃ A : Subalgebra ℂ (U → ℂ), ∀ f : U → ℂ,
        f ∈ A ↔ IsOriginalModuliHolomorphicSection R hg hgenus hΓ hp (U : Set Q) f := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  intro U
  classical
  refine ⟨
    { carrier := {f | IsOriginalModuliHolomorphicSection R hg hgenus hΓ hp (U : Set Q) f}
      zero_mem' := isOriginalModuliHolomorphicSection_const R hg hgenus hΓ hp U U.isOpen 0
      one_mem' := isOriginalModuliHolomorphicSection_const R hg hgenus hΓ hp U U.isOpen 1
      add_mem' := ?_
      mul_mem' := ?_
      algebraMap_mem' := ?_ }, fun _ => Iff.rfl⟩
  · intro f k hf hk z hz hPU
    convert (hf z hz hPU).mul (hk z hz hPU) using 1
    funext w
    change (if h : P w ∈ (U : Set Q) then f ⟨P w, h⟩ * k ⟨P w, h⟩ else 0) =
      (if h : P w ∈ (U : Set Q) then f ⟨P w, h⟩ else 0) *
        (if h : P w ∈ (U : Set Q) then k ⟨P w, h⟩ else 0)
    by_cases h : P w ∈ (U : Set Q)
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h, zero_mul]
  · intro f k hf hk z hz hPU
    convert (hf z hz hPU).add (hk z hz hPU) using 1
    funext w
    change (if h : P w ∈ (U : Set Q) then f ⟨P w, h⟩ + k ⟨P w, h⟩ else 0) =
      (if h : P w ∈ (U : Set Q) then f ⟨P w, h⟩ else 0) +
        (if h : P w ∈ (U : Set Q) then k ⟨P w, h⟩ else 0)
    by_cases h : P w ∈ (U : Set Q)
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h, add_zero]
  · intro c
    exact isOriginalModuliHolomorphicSection_const R hg hgenus hΓ hp U U.isOpen c

end LowDimensionalTopology.Geometry.Teichmuller
