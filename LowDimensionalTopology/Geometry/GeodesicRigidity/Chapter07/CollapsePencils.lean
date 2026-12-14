module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.CollapseIncidence

/-! # Generic labels and the exceptional lines of a pencil -/

@[expose] public section
noncomputable section

open Set Function Filter

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Collapse

open AnalyticZeroLines Envelope

theorem column_cancel_left (A : Matrix3) (v : Column) : A⁻¹.val.mulVec (A.val.mulVec v) = v := by
  rw [← column_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem acts_comp {A B : Matrix3} {x y z : Point} (hB : ActsAt B x y) (hA : ActsAt A y z) :
    ActsAt (A*B) x z := by
  change Proportional ((A*B).val.mulVec (lift x)) (lift z)
  rw [column_mul]
  exact (Proportional.mulVec A hB).trans hA

theorem acts_cancel {G B : Matrix3} {x y z : Point} (hg : ActsAt G y z) (hb : ActsAt (G*B) x z) :
    ActsAt B x y := by
  have hh := Proportional.mulVec G⁻¹ (Proportional.trans hb (Proportional.symm hg))
  change Proportional (G⁻¹.val.mulVec ((G*B).val.mulVec (lift x))) (G⁻¹.val.mulVec (G.val.mulVec (lift y))) at hh
  change Proportional (B.val.mulVec (lift x)) (lift y)
  simpa only [column_mul, column_cancel_left] using hh

structure DeckFamily {T : Type*} (D : Set Point) (π : Point → T) where
  matrices : Set Matrix3
  countable : matrices.Countable
  orbit : ∀ x ∈ D, ∀ y ∈ D, π x = π y → ∃ G ∈ matrices, ActsAt G x y
  forward : ∀ G ∈ matrices, ∀ x ∈ D, ∃ y ∈ D, ActsAt G x y ∧ π y = π x
  backward : ∀ G ∈ matrices, ∀ y ∈ D, ∃ x ∈ D, ActsAt G x y ∧ π x = π y

structure LocalMap (T : Type*) where
  U : Set Point
  D : Set Point
  openU : IsOpen U
  F : Point → T
  π : Point → T
  injective : InjOn F U
  lifts : DeckLifts D π
  deck : DeckFamily D π
  contains : ∀ L : AffineLine, ∃ M : AffineLine, ∀ x ∈ U ∩ line L, F x ∈ carrier D π M

variable {T : Type*} (K : LocalMap T)

def LocalMap.agrees (A : Matrix3) : Set Point :=
  {x ∈ K.U | ∃ y ∈ K.D, ActsAt A x y ∧ K.F x = K.π y}

def LocalMap.certificate (A : Matrix3) (L : AffineLine) : Prop :=
  ∀ x ∈ K.U ∩ line L, ∃ y ∈ K.D, K.π y = K.F x ∧ incidentForm L (pull A y) = 0

def LocalMap.regular (P : Set Matrix3) (a : Point) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, ∀ G ∈ K.deck.matrices, Proportional (imageColumn A a) (imageColumn (G*B) a) →
    GloballyProportional A (G*B)

theorem LocalMap.residual_regular {P : Set Matrix3} (hP : P.Countable) :
    ∀ᶠ x in residual Point, K.regular P x := by
  let : Countable P := hP
  let : Countable K.deck.matrices := K.deck.countable
  have he (A B : P) (G : K.deck.matrices) : ∀ᶠ x in residual Point,
      Proportional (imageColumn A.1 x) (imageColumn (G.1*B.1) x) → GloballyProportional A.1 (G.1*B.1) := by
    by_cases hg : GloballyProportional A.1 (G.1*B.1)
    · exact Eventually.of_forall fun _ _ => hg
    · exact (show ∀ᶠ x in residual Point, ¬Proportional (imageColumn A.1 x) (imageColumn (G.1*B.1) x)
        from meagre_coincidences hg).mono fun _ hh h => False.elim (hh h)
  have hall : ∀ᶠ x in residual Point, ∀ A B : P, ∀ G : K.deck.matrices,
      Proportional (imageColumn A.1 x) (imageColumn (G.1*B.1) x) → GloballyProportional A.1 (G.1*B.1) :=
    eventually_countable_forall.mpr fun A => eventually_countable_forall.mpr fun B =>
      eventually_countable_forall.mpr (he A B)
  exact hall.mono fun _ h A hA B hB G hG => h ⟨A,hA⟩ ⟨B,hB⟩ ⟨G,hG⟩

theorem LocalMap.equal_agreement {A B G : Matrix3} (hG : G ∈ K.deck.matrices)
    (hg : GloballyProportional A (G*B)) : K.agrees A = K.agrees B := by
  ext x
  constructor
  · rintro ⟨hx, y, hy, ha, he⟩
    obtain ⟨z, hz, hzy, hπ⟩ := K.deck.backward G hG y hy
    exact ⟨hx, z, hz, acts_cancel hzy ((hg x).symm.trans ha), he.trans hπ.symm⟩
  · rintro ⟨hx, z, hz, hb, he⟩
    obtain ⟨y, hy, hzy, hπ⟩ := K.deck.forward G hG z hz
    exact ⟨hx, y, hy, (hg x).trans (acts_comp hb hzy), he.trans hπ.symm⟩

theorem LocalMap.unique_at_regular {P : Set Matrix3} {a : Point} (hr : K.regular P a)
    {A B : Matrix3} (hA : A ∈ P) (hB : B ∈ P) (ha : a ∈ K.agrees A) (hb : a ∈ K.agrees B) :
    K.agrees A = K.agrees B := by
  obtain ⟨_, u, hu, hau, hFu⟩ := ha
  obtain ⟨_, v, hv, hbv, hFv⟩ := hb
  obtain ⟨g, hg, hgv⟩ := K.deck.orbit v hv u hu (hFv.symm.trans hFu)
  exact K.equal_agreement hg (hr A hA B hB g hg (Proportional.trans hau
    (Proportional.symm (acts_comp hbv hgv))))

theorem LocalMap.certificate_of_heavy {A : Matrix3} {L : AffineLine} (hh : Heavy (K.agrees A) L) :
    K.certificate A L := by
  obtain ⟨p, hl, _, y, hy, hxy, _⟩ := hh.points
  obtain ⟨M, hm⟩ := exists_image_line (on_image_line_of_acts hl hxy)
  obtain ⟨N, hn⟩ := K.contains L
  have he : carrier K.D K.π N = carrier K.D K.π M := by
    by_contra hne
    apply hh
    apply countable_of_injective_of_countable_image (s := line L ∩ K.agrees A) (f := K.F)
      (K.injective.mono (fun x hx => hx.2.1))
    apply (K.lifts.inter_countable hne).mono
    rintro _ ⟨x, ⟨hxL, hxU, w, hw, hxw, hF⟩, rfl⟩
    exact ⟨hn x ⟨hxU, hxL⟩, w, ⟨(hm w).mpr (on_image_line_of_acts hxL hxw), hw⟩, hF.symm⟩
  intro x hx
  obtain ⟨w, hw, hπ⟩ := (he ▸ hn x hx : K.F x ∈ carrier K.D K.π M)
  exact ⟨w, hw.2, hπ, (hm w).mp hw.1⟩

theorem LocalMap.countable_unavailable_pencil {a : Point} (ha : a ∈ K.U) {P : Set Matrix3}
    (hP : P.Countable) (hn : ∀ A ∈ P, a ∉ K.agrees A) :
    {L : AffineLine | a ∈ line L ∧ ∃ A ∈ P, K.certificate A L}.Countable := by
  let Y := {y ∈ K.D | K.π y = K.F a}
  let Z := ⋃ A ∈ P, pull A '' Y
  have hz : Z.Countable := hP.biUnion fun A _ => (K.lifts.fibers (K.F a)).image (pull A)
  have hm (v) (hv : v ∈ Z) : ¬ ∃ t : ℝ, v = t • lift a := by
    obtain ⟨A, hA, y, hy, rfl⟩ := mem_iUnion₂.mp hv
    rintro ⟨t, he⟩
    exact hn A hA ⟨ha, y, hy.1, acts_of_pull_smul he, hy.2.symm⟩
  refine (hz.biUnion fun v hv => (pencil_through_column a v (hm v hv)).countable).mono ?_
  rintro L ⟨hL, A, hA, hcert⟩
  obtain ⟨y, hy, hf, hinc⟩ := hcert a ⟨ha,hL⟩
  exact mem_iUnion₂.mpr ⟨pull A y, mem_iUnion₂.mpr ⟨A,hA,y,⟨hy,hf⟩,rfl⟩,hL,hinc⟩

theorem LocalMap.countable_light_lines {P : Set Matrix3} (hP : P.Countable)
    (hcover : K.U ⊆ ⋃ A ∈ P, K.agrees A) {a : Point} {A : Matrix3} (hA : A ∈ P)
    (ha : a ∈ K.agrees A) (hr : K.regular P a) :
    {L : AffineLine | a ∈ line L ∧ ¬ Heavy (K.agrees A) L}.Countable := by
  let Q := {B ∈ P | a ∉ K.agrees B}
  have hQ : Q.Countable := hP.mono (fun _ h => h.1)
  apply (K.countable_unavailable_pencil ha.1 hQ (fun _ h => h.2)).mono
  rintro L ⟨hL, hlight⟩
  let : Countable P := hP
  have hc : K.U ⊆ ⋃ i : P, K.agrees i.1 := by
    intro p hp
    obtain ⟨B, hB, hpb⟩ := mem_iUnion₂.mp (hcover hp)
    exact mem_iUnion.mpr ⟨⟨B,hB⟩, hpb⟩
  obtain ⟨B, hb⟩ := heavy_of_cover (L := L) (line_open_not_countable (L := L) K.openU ⟨a,hL,ha.1⟩) hc
  have hnb : a ∉ K.agrees B.1 := fun hh =>
    hlight (by simpa only [K.unique_at_regular hr hA B.2 ha hh] using hb)
  exact ⟨hL, B.1, ⟨B.2, hnb⟩, K.certificate_of_heavy hb⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.Collapse
