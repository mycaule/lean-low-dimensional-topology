module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.DeckProjection

@[expose] public section
noncomputable section

open Set Matrix
open scoped UpperHalfPlane MatrixGroups OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RiemannSurface X} {R' : RiemannSurface Y}

private theorem off_moved_endpoint (T : HyperbolicSurfaceModel R') {M Q : HalfPlaneLine}
    (c : NativeLineChart M) (g : T.halfPlaneDeckGroup) {B w : ℍ} (hw : w ∈ M.carrier)
    (hB : B ∈ Q.carrier) (hgw : g • w ∈ Q.carrier) (hBw : B ≠ g • w)
    (hneq : projectedCarrier T.halfPlaneCover Q ≠ projectedCarrier T.halfPlaneCover M) :
    movedForm c g.val (pointColumn B) ≠ 0 := by
  intro hz
  obtain ⟨N, hN⟩ := Hyperbolic.Isometry.halfPlane_image_hLine (isometry_smul ℍ g.val) M
  have hB' : g⁻¹ • B ∈ M.carrier := (movedForm_carrier c g.val (g⁻¹ • B)).mpr (by
    change movedForm c g.val (pointColumn (g • (g⁻¹ • B))) = 0
    rwa [smul_inv_smul])
  have hBN : B ∈ N.carrier := hN ▸ ⟨g⁻¹ • B, hB', smul_inv_smul g B⟩
  have hwN : g • w ∈ N.carrier := hN ▸ mem_image_of_mem _ hw
  apply hneq
  rw [Q.eq_of_two_points N hBw hB hgw hBN hwN]
  exact (model_projectedCarrier_eq_iff_exists_deck T N M).mpr ⟨g, hN⟩

private theorem connector_lift_through (T : HyperbolicSurfaceModel R')
    (Q : HalfPlaneLine) (B : ℍ) (hB : T.halfPlaneCover B ∈ projectedCarrier T.halfPlaneCover Q) :
    ∃ N : HalfPlaneLine, B ∈ N.carrier ∧
      projectedCarrier T.halfPlaneCover N = projectedCarrier T.halfPlaneCover Q := by
  obtain ⟨u, hu, hπ⟩ := hB
  obtain ⟨g, hg⟩ := (T.halfPlaneCover_eq_iff_exists_deck u B).mp hπ
  obtain ⟨N, hN⟩ := Hyperbolic.Isometry.halfPlane_image_hLine (isometry_smul ℍ g.val) Q
  exact ⟨N, hN ▸ ⟨u, hu, hg⟩, (model_projectedCarrier_eq_iff_exists_deck T N Q).mpr ⟨g, hN⟩⟩

theorem realized_projection_labels (S : HyperbolicSurfaceModel R) (T : HyperbolicSurfaceModel R')
    (f : X → Y) (hf : Function.Injective f) {L₁ L₂ M₁ M₂ C : HalfPlaneLine}
    (c : NativeLineChart M₁) (e : NativeLineChart M₂)
    (h₁ : f '' projectedCarrier S.halfPlaneCover L₁ = projectedCarrier T.halfPlaneCover M₁)
    (h₂ : f '' projectedCarrier S.halfPlaneCover L₂ = projectedCarrier T.halfPlaneCover M₂)
    (hC : ∃ Q, f '' projectedCarrier S.halfPlaneCover C = projectedCarrier T.halfPlaneCover Q)
    (hn₁ : projectedCarrier S.halfPlaneCover C ≠ projectedCarrier S.halfPlaneCover L₁)
    (hn₂ : projectedCarrier S.halfPlaneCover C ≠ projectedCarrier S.halfPlaneCover L₂)
    {a u v B w z : ℍ} (ha : a ∈ C.carrier) (hu : u ∈ C.carrier) (hv : v ∈ C.carrier)
    (hau : S.halfPlaneCover a ≠ S.halfPlaneCover u) (hav : S.halfPlaneCover a ≠ S.halfPlaneCover v)
    (hw : w ∈ M₁.carrier) (hz : z ∈ M₂.carrier)
    (hB : T.halfPlaneCover B = f (S.halfPlaneCover a))
    (hwπ : T.halfPlaneCover w = f (S.halfPlaneCover u))
    (hzπ : T.halfPlaneCover z = f (S.halfPlaneCover v)) :
    ∃ g k : T.halfPlaneDeckGroup, (deckProjectionMatrix c e g.val k.val (pointColumn B)).det ≠ 0 ∧
      matrixProjectivity (deckProjectionMatrix c e g.val k.val (pointColumn B)) •
        (c.coord w : OnePoint ℝ) = (e.coord z : OnePoint ℝ) := by
  obtain ⟨Q, hQ⟩ := hC
  have hB' : T.halfPlaneCover B ∈ projectedCarrier T.halfPlaneCover Q := by
    rw [hB, ← hQ]
    exact mem_image_of_mem f (mem_image_of_mem S.halfPlaneCover ha)
  obtain ⟨N, hBN, hN⟩ := connector_lift_through T Q B hB'
  have endpoint (p v : ℍ) (hp : p ∈ C.carrier) (hπ : T.halfPlaneCover v = f (S.halfPlaneCover p)) :
      ∃ g : T.halfPlaneDeckGroup, g • v ∈ N.carrier := by
    have hx : T.halfPlaneCover v ∈ projectedCarrier T.halfPlaneCover N := by
      rw [hN, ← hQ, hπ]
      exact mem_image_of_mem f (mem_image_of_mem S.halfPlaneCover hp)
    obtain ⟨q, hq, he⟩ := hx
    obtain ⟨g, hg⟩ := (T.halfPlaneCover_eq_iff_exists_deck v q).mp he.symm
    exact ⟨g, hg.symm ▸ hq⟩
  obtain ⟨g, hg⟩ := endpoint u w hu hwπ
  obtain ⟨k, hk⟩ := endpoint v z hv hzπ
  have hBd (j : T.halfPlaneDeckGroup) (p v : ℍ) (hp : S.halfPlaneCover a ≠ S.halfPlaneCover p)
      (hπ : T.halfPlaneCover v = f (S.halfPlaneCover p)) : B ≠ j • v := by
    intro h
    apply hp
    apply hf
    calc
      _ = T.halfPlaneCover B := hB.symm
      _ = T.halfPlaneCover (j • v) := congrArg T.halfPlaneCover h
      _ = _ := ((T.mem_halfPlaneDeckGroup j.val).mp j.property v).trans hπ
  have hBg := hBd g u w hau hwπ
  have hBk := hBd k v z hav hzπ
  have hoff₁ := off_moved_endpoint T c g hw hBN hg hBg (by
    rw [hN, ← hQ, ← h₁]
    exact hf.image_injective.ne hn₁)
  have hoff₂ := off_moved_endpoint T e k hz hBN hk hBk (by
    rw [hN, ← hQ, ← h₂]
    exact hf.image_injective.ne hn₂)
  exact ⟨g, k, deckProjectionMatrix_det c e g.val k.val hoff₁ hoff₂,
    deckProjectionMatrix_at c e g.val k.val N hw hz hBg hBk hBN hg hk hoff₁ hoff₂⟩

def repairProjectivity (x y : ℝ) : PGL(2, ℝ) :=
  Matrix.ProjGenLinGroup.mk (GeneralLinearGroup.upperRightHom (y-x))

theorem repairProjectivity_at (x y : ℝ) :
    repairProjectivity x y • (x : OnePoint ℝ) = (y : OnePoint ℝ) := by
  rw [repairProjectivity, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [GeneralLinearGroup.upperRightHom]

theorem projection_countable_branches {I : Type*}
    (S : HyperbolicSurfaceModel R) (T : HyperbolicSurfaceModel R') (f : X → Y)
    (hf : Function.Injective f) (hfull : ∀ L : HalfPlaneLine, ∃ M,
      f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M)
    {L₁ L₂ M₁ M₂ : HalfPlaneLine} (c : NativeLineChart M₁) (e : NativeLineChart M₂)
    (h₁ : f '' projectedCarrier S.halfPlaneCover L₁ = projectedCarrier T.halfPlaneCover M₁)
    (h₂ : f '' projectedCarrier S.halfPlaneCover L₂ = projectedCarrier T.halfPlaneCover M₂)
    (a : ℍ) (haL : a ∉ L₁.carrier) (u v w z : I → ℍ) (hui : Function.Injective u)
    (hvi : Function.Injective v) (hu : ∀ i, u i ∈ L₁.carrier)
    (C : I → HalfPlaneLine)
    (hC : ∀ i, a ∈ (C i).carrier ∧ u i ∈ (C i).carrier ∧ v i ∈ (C i).carrier)
    (hw : ∀ i, w i ∈ M₁.carrier ∧ T.halfPlaneCover (w i) = f (S.halfPlaneCover (u i)))
    (hz : ∀ i, z i ∈ M₂.carrier ∧ T.halfPlaneCover (z i) = f (S.halfPlaneCover (v i))) :
    ∃ G : Set PGL(2, ℝ), G.Countable ∧ ∀ i, ∃ P ∈ G,
      P • (c.coord (w i) : OnePoint ℝ) = (e.coord (z i) : OnePoint ℝ) := by
  classical
  let := S.halfPlaneDeckGroup_countable
  let := T.halfPlaneDeckGroup_countable
  obtain ⟨B, hB⟩ := T.halfPlaneCover_surjective (f (S.halfPlaneCover a))
  let family := fun p : T.halfPlaneDeckGroup × T.halfPlaneDeckGroup =>
    matrixProjectivity (deckProjectionMatrix c e p.1.val p.2.val (pointColumn B))
  have hCi : Function.Injective C := by
    intro i j he
    have hn : C i ≠ L₁ := fun h => haL (h ▸ (hC i).1)
    apply hui
    exact HalfPlaneLine.inter_subsingleton hn ⟨(hC i).2.1, hu i⟩ ⟨he.symm ▸ (hC j).2.1, hu j⟩
  let F := S.halfPlaneCover ⁻¹' {S.halfPlaneCover a}
  have hF : F.Countable := projectionFiber_countable S.halfPlaneCover_eq_iff_exists_deck _
  let K (L : HalfPlaneLine) := {N : HalfPlaneLine |
    projectedCarrier S.halfPlaneCover N = projectedCarrier S.halfPlaneCover L}
  let bad := (u ⁻¹' F ∪ v ⁻¹' F) ∪ (C ⁻¹' K L₁ ∪ C ⁻¹' K L₂)
  have hb : bad.Countable := ((hF.preimage hui).union (hF.preimage hvi)).union
    (((countable_native_lifts S L₁).preimage hCi).union
      ((countable_native_lifts S L₂).preimage hCi))
  let repair := fun i => repairProjectivity (c.coord (w i)) (e.coord (z i))
  refine ⟨range family ∪ repair '' bad, (countable_range family).union (hb.image repair),
    fun i => ?_⟩
  by_cases hi : i ∈ bad
  · exact ⟨repair i, Or.inr ⟨i, hi, rfl⟩, repairProjectivity_at _ _⟩
  have hau : S.halfPlaneCover a ≠ S.halfPlaneCover (u i) :=
    fun h => hi (Or.inl (Or.inl h.symm))
  have hav : S.halfPlaneCover a ≠ S.halfPlaneCover (v i) :=
    fun h => hi (Or.inl (Or.inr h.symm))
  obtain ⟨g, k, _, hp⟩ := realized_projection_labels S T f hf c e h₁ h₂ (hfull (C i))
    (fun h => hi (Or.inr (Or.inl h))) (fun h => hi (Or.inr (Or.inr h)))
    (hC i).1 (hC i).2.1 (hC i).2.2 hau hav (hw i).1 (hz i).1 hB (hw i).2 (hz i).2
  exact ⟨family (g,k), Or.inl ⟨(g,k), rfl⟩, hp⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
