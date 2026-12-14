module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.ModelCarriers
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.KleinLinePlanes
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

open Hyperbolic Surfaces

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def ProjectiveCoverAgreementAt (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (f : X → Y) (A : Matrix.GeneralLinearGroup (Fin 3) ℝ) (z : ℍ) : Prop :=
  projectiveAffineDenominator A.val (halfPlaneKleinCoordinate z) ≠ 0 ∧
    ∃ w : ℍ, halfPlaneKleinCoordinate w = projectiveAffineImage A.val (halfPlaneKleinCoordinate z) ∧
      T.model.halfPlaneCover w = f (S.model.halfPlaneCover z)

theorem real_open_not_countable {V : Set ℝ} (ho : IsOpen V) (hn : V.Nonempty) :
    ¬ V.Countable := by
  intro hc
  obtain ⟨t, ht, hnot⟩ := (hc.dense_compl ℝ).inter_open_nonempty V ho hn
  exact hnot ht

theorem local_projective_carrier (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (f : X → Y) (hf : Function.Bijective f) (A : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {U : Set ℂ} (hU : IsOpen U)
    (hlocal : ∀ z, halfPlaneKleinCoordinate z ∈ U → ProjectiveCoverAgreementAt S T f A z)
    (L : HalfPlaneLine) (P : Submodule ℝ (Fin 3 → ℝ)) (hP : Module.finrank ℝ P = 2)
    (hL : ∀ z, z ∈ L.carrier ↔ complexAffineLift (halfPlaneKleinCoordinate z) ∈ P)
    (hmeets : ∃ z ∈ L.carrier, halfPlaneKleinCoordinate z ∈ U)
    (hpres : ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M) :
    ∃ N, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover N ∧
      ∀ w, w ∈ N.carrier ↔
        complexAffineLift (halfPlaneKleinCoordinate w) ∈ mappedKleinPlane A P := by
  classical
  obtain ⟨γ, hγ, hrange⟩ := L.exists_isometric_param
  let V := (halfPlaneKleinCoordinate ∘ γ) ⁻¹' U
  have hVo : IsOpen V := hU.preimage (isOpenEmbedding_halfPlaneKleinCoordinate.continuous.comp
    hγ.continuous)
  obtain ⟨z, hz, hzU⟩ := hmeets
  rw [← hrange] at hz
  obtain ⟨s, rfl⟩ := hz
  have hs : s ∈ V := hzU
  have hγL (t : ℝ) : γ t ∈ L.carrier := hrange ▸ mem_range_self t
  choose W hcoord hπ using fun t : V => (hlocal (γ t) t.property).2
  have hWi : Function.Injective W := by
    intro j k hjk
    apply Subtype.ext
    apply hγ.injective
    apply halfPlaneKleinCoordinate_injective
    apply projectiveAffineImage_injOn A (hlocal (γ j) j.property).1 (hlocal (γ k) k.property).1
    exact (hcoord j).symm.trans ((congrArg halfPlaneKleinCoordinate hjk).trans (hcoord k))
  have hW (t : V) : complexAffineLift (halfPlaneKleinCoordinate (W t)) ∈ mappedKleinPlane A P := by
    rw [hcoord t]
    exact image_mem_mappedKleinPlane A P ((hL _).mp (hγL t)) (hlocal (γ t) t.property).1
  obtain ⟨t, ht, hts⟩ :=
    ((Set.countable_singleton s).dense_compl ℝ).inter_open_nonempty V hVo ⟨s, hs⟩
  let j : V := ⟨s, hs⟩
  let k : V := ⟨t, ht⟩
  have hkj : W k ≠ W j := fun he => hts (congrArg Subtype.val (hWi he))
  obtain ⟨N, hN⟩ := exists_halfPlaneLine_of_kleinPlane (mappedKleinPlane A P)
    ((finrank_mappedKleinPlane A P).trans hP) hkj (hW k) (hW j)
  obtain ⟨M, hM⟩ := hpres
  refine ⟨N, hM.trans ?_, hN⟩
  by_contra hne
  let Q := projectedCarrier T.model.halfPlaneCover M ∩ projectedCarrier T.model.halfPlaneCover N
  have hQ : Q.Countable := model_projectedCarrier_inter_countable_of_ne T.model M N hne
  have hslice (y : Y) : {u : ℝ | f (S.model.halfPlaneCover (γ u)) = y}.Countable := by
    obtain ⟨x, rfl⟩ := hf.surjective y
    simpa only [hf.injective.eq_iff] using model_parameterFiber_countable S.model hγ x
  have hu : (⋃ y ∈ Q, {u : ℝ | f (S.model.halfPlaneCover (γ u)) = y}).Countable :=
    hQ.biUnion fun y _ => hslice y
  apply real_open_not_countable hVo ⟨s, hs⟩
  apply hu.mono
  intro u huV
  let v : V := ⟨u, huV⟩
  have hyM : f (S.model.halfPlaneCover (γ u)) ∈ projectedCarrier T.model.halfPlaneCover M := by
    rw [← hM]
    exact mem_image_of_mem f (mem_image_of_mem S.model.halfPlaneCover (hγL u))
  have hyN : f (S.model.halfPlaneCover (γ u)) ∈ projectedCarrier T.model.halfPlaneCover N :=
    ⟨W v, (hN _).mpr (hW v), hπ v⟩
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨show _ ∈ Q from ⟨hyM, hyN⟩, rfl⟩⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity
