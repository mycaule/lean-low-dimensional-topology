module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Similarity
public import Mathlib.Order.Atoms

/-!
# Intrinsic segments and the link of a maximally noded point

In a uniquely geodesic space betweenness can be read from the triangle equality.
Wolpert's description makes the stratum through a point recoverable from this
relation. For a pants decomposition the incident strata are labelled by subsets
of the curves left unpinched. We recover the single-curve strata as the atoms
of this inclusion order, without invoking invariance of manifold dimension.
-/

@[expose] public section

noncomputable section

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {r : ℝ}

/-- Strict betweenness, excluding the two endpoints. -/
def Between (a x b : X) : Prop :=
  x ≠ a ∧ x ≠ b ∧ dist a x + dist x b = dist a b

/-- Union of the open minimizing segments containing a point, retaining the
point itself even if there is no such segment. -/
def piece (x : X) : Set X :=
  {y | x = y ∨ ∃ a b, Between a x b ∧ Between a y b}

/-- The zero-dimensional pieces. -/
def Node (X : Type*) [MetricSpace X] := {x : X // piece x = {x}}

/-- Pieces incident to a specified point. This includes the vertex itself. -/
def Incident (p : X) := {s : Set X // (∃ x, piece x = s) ∧ p ∈ closure s}

namespace Similarity

variable (f : Similarity X Y r)

theorem between_iff (a x b : X) :
    Between (f.equiv a) (f.equiv x) (f.equiv b) ↔ Between a x b := by
  simp only [Between, ne_eq, f.equiv.injective.eq_iff, f.scales, ← mul_add,
    mul_right_inj' f.positive.ne']

theorem image_piece (x : X) : f.equiv '' piece x = piece (f.equiv x) := by
  ext z
  obtain ⟨y, rfl⟩ := f.equiv.surjective z
  rw [f.equiv.image_eq_preimage_symm, Set.mem_preimage, Equiv.symm_apply_apply]
  constructor
  · rintro (rfl | ⟨a, b, hx, hy⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨_, _, (f.between_iff a x b).mpr hx, (f.between_iff a y b).mpr hy⟩
  · rintro (h | ⟨a, b, hx, hy⟩)
    · exact Or.inl (f.equiv.injective h)
    obtain ⟨u, rfl⟩ := f.equiv.surjective a
    obtain ⟨v, rfl⟩ := f.equiv.surjective b
    exact Or.inr ⟨u, v, (f.between_iff u x v).mp hx, (f.between_iff u y v).mp hy⟩

/-- Singleton pieces correspond under every similarity. -/
def nodes : Node X ≃ Node Y :=
  f.equiv.subtypeEquiv fun x => by
    rw [← f.image_piece, ← Set.image_singleton, (Set.image_injective.mpr f.equiv.injective).eq_iff]

theorem image_closure (s : Set X) : f.equiv '' closure s = closure (f.equiv '' s) :=
  f.homeomorph.image_closure s

/-- The induced bijection on all strata incident to a point. -/
def incident (p : X) : Incident p ≃ Incident (f.equiv p) :=
  f.equiv.setCongr.subtypeEquiv fun s => by
    change ((∃ x, piece x = s) ∧ p ∈ closure s) ↔
      ((∃ y, piece y = f.equiv '' s) ∧ f.equiv p ∈ closure (f.equiv '' s))
    rw [← f.image_closure, f.equiv.image_eq_preimage_symm (closure s), Set.mem_preimage,
      Equiv.symm_apply_apply]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (f.image_piece x).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := f.equiv.surjective y
      exact ⟨x, Set.image_injective.mpr f.equiv.injective ((f.image_piece x).trans hy)⟩

theorem closure_le_iff (p : X) (s t : Incident p) :
    closure (f.incident p s).val ⊆ closure (f.incident p t).val ↔ closure s.val ⊆ closure t.val := by
  change closure (f.equiv '' s.val) ⊆ closure (f.equiv '' t.val) ↔ _
  rw [← f.image_closure, ← f.image_closure, Set.image_subset_image_iff f.equiv.injective]

/-- The intrinsic distances on strata in the application are the subtype distances. -/
def restrict {s : Set X} {t : Set Y} (h : f.equiv '' s = t) : Similarity s t r := by
  subst t
  exact ⟨f.equiv.image s, f.positive, fun x y => f.scales x y⟩

end Similarity

/-- Label incident strata by the curves *not* pinched at that stratum. -/
structure Link (p : X) (E : Type*) where
  chart : Set E ≃ Incident p
  frontier : ∀ a b, closure (chart a).val ⊆ closure (chart b).val ↔ a ⊆ b

namespace Link

variable {E D : Type*} {p : X} {q : Y}

/-- Each edge gives one stratum of complexity one. -/
def stratum (A : Link p E) (e : E) : Set X := (A.chart {e}).val

variable (f : Similarity X Y r) (hp : f.equiv p = q) (A : Link p E) (B : Link q D)

include hp in
/-- Recover the entire subset lattice at the image vertex. -/
theorem match_subsets :
    ∃ o : Set E ≃o Set D, ∀ s, f.equiv '' (A.chart s).val = (B.chart (o s)).val := by
  subst q
  let e := (A.chart.trans (f.incident p)).trans B.chart.symm
  have he (s : Set E) : B.chart (e s) = f.incident p (A.chart s) :=
    B.chart.apply_symm_apply _
  have ho : ∀ s t, e s ≤ e t ↔ s ≤ t := by
    intro s t
    rw [← B.frontier, ← A.frontier, he, he, f.closure_le_iff]
  exact ⟨⟨e, ho _ _⟩, fun s => congrArg Subtype.val (he s).symm⟩

include hp in
/-- An order isomorphism permutes singletons. The same distance ratio holds
on each corresponding pair of open strata. -/
theorem match_edges :
    ∃ e : E ≃ D, ∀ i, Nonempty (Similarity (A.stratum i) (B.stratum (e i)) r) := by
  obtain ⟨o, ho⟩ := match_subsets f hp A B
  have hs (i : E) : ∃ j, o {i} = {j} :=
    Set.isAtom_iff.mp ((o.isAtom_iff _).mpr (Set.isAtom_singleton i))
  choose e he using hs
  have hi : Function.Injective e := by
    intro i j hij
    apply Set.singleton_injective
    apply o.injective
    rw [he i, he j, hij]
  have hu : Function.Surjective e := by
    intro j
    obtain ⟨i, hi⟩ := Set.isAtom_iff.mp
      ((o.symm.isAtom_iff _).mpr (Set.isAtom_singleton j))
    refine ⟨i, Set.singleton_injective ?_⟩
    rw [← he, ← hi, o.apply_symm_apply]
  refine ⟨Equiv.ofBijective e ⟨hi, hu⟩, fun i => ⟨f.restrict ?_⟩⟩
  exact (ho {i}).trans (congrArg (fun s => (B.chart s).val) (he i))

end Link

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
