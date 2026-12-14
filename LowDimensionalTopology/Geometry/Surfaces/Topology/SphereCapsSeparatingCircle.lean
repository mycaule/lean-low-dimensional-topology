/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.ClosedSurfaceFiniteDiscAvoidance
public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.SphereDisc

/-!
# An actual separating circle between at least four genuine spherical caps

Two target caps are placed in one open Jordan side and every remaining
cap in the other open side. Finite genuine-disc matching transports this
configuration to the unchanged given caps. The resulting actual embedded
circle avoids all whole caps, and every possible closed-disc side contains
at least two distinct entire caps. The complete Jordan-side uniqueness
statement is retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface

/-- A genuine closed disc has a point strictly away from its intrinsic
boundary, on the same unchanged actual carrier. -/
theorem closedDisc_diff_boundary_nonempty
    {S : Type*} [TopologicalSpace S] {D : Set S} (hD : IsClosedDisc D) :
    (D \ discBd D).Nonempty := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  have hx : g 0 ∈ g '' Metric.ball (0 : ℂ) 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  refine ⟨g 0, ?_, ?_⟩
  · exact c.union_ball.1 ▸ Or.inl hx
  · exact disjoint_left.mp c.union_ball.2 hx

/-- The open part of one actual Jordan side is exactly the complement
of the other closed side. -/
theorem jordanSide_diff_eq_compl
    {S : Type*} [TopologicalSpace S] {D E F : Set S}
    (hcover : D ∪ E = univ) (hmeet : D ∩ E = F) : D \ F = Eᶜ := by
  ext x
  constructor
  · intro hx hxE
    exact hx.2 (hmeet ▸ ⟨hx.1, hxE⟩)
  · intro hx
    refine ⟨(show x ∈ D ∪ E from hcover ▸ mem_univ x).resolve_right hx, ?_⟩
    intro hxF
    exact hx (show x ∈ E from ((hmeet.symm ▸ hxF : x ∈ D ∩ E)).2)

/-- At least four arbitrary genuine disjoint caps in the same sphere
admit an actual avoiding circle. Every actual closed-disc side contains
two distinct complete caps away from the circle. -/
theorem sphere_caps_exists_separating_oArc
    {S : Type} [TopologicalSpace S]
    (hS : IsClosedSurface S) (hsphere : IsSphere S)
    {n : ℕ} (hn : 4 ≤ n) (A : Fin n → Set S)
    (hA : ∀ i, IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ F : Set S, IsOArc F ∧ F ⊆ (⋃ i, A i)ᶜ ∧ SphereDiscAt S F ∧
      ∀ D : Set S, IsClosedDisc D → discBd D = F →
        ∃ i j : Fin n, i ≠ j ∧ A i ⊆ D \ F ∧ A j ⊆ D \ F := by
  let := hS.2.1
  let eS := Classical.choice hsphere
  let : ConnectedSpace S := eS.symm.surjective.connectedSpace eS.symm.continuous
  let i₀ : Fin n := ⟨0, by omega⟩
  let F₀ := discBd (A i₀)
  have hF₀ : IsOArc F₀ := (hA i₀).isOArc_discBd
  obtain ⟨D, E, hDE, hD, hE, hbD, hbE, hcover, hmeet, hcomponents, huniq⟩ :=
    sphere_disc S hsphere F₀ hF₀
  have hUD : IsOpen (D \ F₀) := by
    rw [jordanSide_diff_eq_compl hcover hmeet]
    exact hE.isCompact.isClosed.isOpen_compl
  have hUE : IsOpen (E \ F₀) := by
    rw [jordanSide_diff_eq_compl (by rw [union_comm]; exact hcover)
      (by rw [inter_comm]; exact hmeet)]
    exact hD.isCompact.isClosed.isOpen_compl
  have hUDne : (D \ F₀).Nonempty := hbD ▸ closedDisc_diff_boundary_nonempty hD
  have hUEne : (E \ F₀).Nonempty := hbE ▸ closedDisc_diff_boundary_nonempty hE
  obtain ⟨B, hB, hBsub, hBdis⟩ :=
    exists_disjoint_closed_discs_in_open hS (D \ F₀) hUD hUDne 2
  obtain ⟨C, hC, hCsub, hCdis⟩ :=
    exists_disjoint_closed_discs_in_open hS (E \ F₀) hUE hUEne (n - 2)
  let A' (i : Fin n) : Set S :=
    if h : i.val < 2 then B ⟨i.val, h⟩ else C ⟨i.val - 2, by omega⟩
  have hA' (i : Fin n) : IsClosedDisc (A' i) := by
    dsimp only [A']
    split_ifs with hi
    · exact hB _
    · exact hC _
  have hsmall (i : Fin n) (hi : i.val < 2) : A' i ⊆ D \ F₀ := by
    simpa only [A', dite_eq_left hi] using hBsub ⟨i.val, hi⟩
  have hlarge (i : Fin n) (hi : ¬ i.val < 2) : A' i ⊆ E \ F₀ := by
    simpa only [A', dite_eq_right hi] using hCsub ⟨i.val - 2, by omega⟩
  have hUdis : Disjoint (D \ F₀) (E \ F₀) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hx.2 (hmeet ▸ ⟨hx.1, hy.1⟩)
  have hA'dis : Pairwise (fun i j => Disjoint (A' i) (A' j)) := by
    intro i j hij
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · dsimp only [A']
      rw [dite_eq_left hi, dite_eq_left hj]
      exact hBdis (fun h => hij (Fin.ext (congrArg (fun k : Fin 2 => k.val) h)))
    · exact hUdis.mono (hsmall i hi) (hlarge j hj)
    · exact hUdis.symm.mono (hlarge i hi) (hsmall j hj)
    · dsimp only [A']
      rw [dite_eq_right hi, dite_eq_right hj]
      apply hCdis
      intro h
      have he := congrArg (fun k : Fin (n - 2) => k.val) h
      change i.val - 2 = j.val - 2 at he
      apply hij
      apply Fin.ext
      omega
  obtain ⟨e, he, _hfix⟩ := exists_disc_family_match (κ := Fin 0) hS
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by intro i; exact Fin.elim0 i)
    A A' hA hA' hdis hA'dis
    (by intro i k; exact Fin.elim0 k) (by intro i k; exact Fin.elim0 k)
  let F := e.symm '' F₀
  have heF : e '' F = F₀ := by
    dsimp only [F]
    rw [image_image]
    simp
  have hF : IsOArc F := hF₀.image e.symm.continuous.continuousOn e.continuous.continuousOn
    (fun x _ => e.apply_symm_apply x)
  have havoid : F ⊆ (⋃ i, A i)ᶜ := by
    intro x hxF hxA
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxA
    have hxe : e x ∈ A' i := he i ▸ mem_image_of_mem e hxi
    have hxF₀ : e x ∈ F₀ := heF ▸ mem_image_of_mem e hxF
    by_cases hi : i.val < 2
    · exact (hsmall i hi hxe).2 hxF₀
    · exact (hlarge i hi hxe).2 hxF₀
  have hJordan : SphereDiscAt S F :=
    (show SphereDiscAt S F₀ from
      ⟨D, E, hDE, hD, hE, hbD, hbE, hcover, hmeet, hcomponents, huniq⟩).transport e.symm
  refine ⟨F, hF, havoid, hJordan, ?_⟩
  intro Δ hΔ hbΔ
  obtain ⟨hΔe, hbΔe⟩ := hΔ.image e.continuous.continuousOn e.symm.continuous.continuousOn
    (fun x _ => e.symm_apply_apply x)
  have hbΔ₀ : discBd (e '' Δ) = F₀ := by rw [hbΔe, hbΔ, heF]
  have hcap (i : Fin n) {Q : Set S} (hi : A' i ⊆ Q \ F₀) (hQ : e '' Δ = Q) :
      A i ⊆ Δ \ F := by
    intro x hx
    have hxe : e x ∈ A' i := he i ▸ mem_image_of_mem e hx
    have hxQ := hi hxe
    have hxΔ : x ∈ Δ := by
      obtain ⟨y, hy, hyx⟩ := hQ.symm ▸ hxQ.1
      exact e.injective hyx ▸ hy
    exact ⟨hxΔ, fun hxF => hxQ.2 (heF ▸ mem_image_of_mem e hxF)⟩
  rcases huniq (e '' Δ) hΔe hbΔ₀ with h | h
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, hcap _ (hsmall _ (by change 0 < 2; omega)) h,
      hcap _ (hsmall _ (by change 1 < 2; omega)) h⟩
    intro heq
    have hv : (0 : ℕ) = 1 := congrArg (fun k : Fin n => k.val) heq
    omega
  · refine ⟨⟨2, by omega⟩, ⟨3, by omega⟩, ?_, hcap _ (hlarge _ (by change ¬2 < 2; omega)) h,
      hcap _ (hlarge _ (by change ¬3 < 2; omega)) h⟩
    intro heq
    have hv : (2 : ℕ) = 3 := congrArg (fun k : Fin n => k.val) heq
    omega

/-- A literal continuous injective circle in the unchanged sphere avoids
all genuine caps and retains the complete Jordan-side uniqueness and the
two-whole-caps-per-side conclusion. -/
theorem sphere_caps_exists_separating_circle
    {S : Type} [TopologicalSpace S]
    (hS : IsClosedSurface S) (hsphere : IsSphere S)
    {n : ℕ} (hn : 4 ≤ n) (A : Fin n → Set S)
    (hA : ∀ i, IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ f : C(Circle, S), Function.Injective f ∧ range f ⊆ (⋃ i, A i)ᶜ ∧
      SphereDiscAt S (range f) ∧
      ∀ D : Set S, IsClosedDisc D → discBd D = range f →
        ∃ i j : Fin n, i ≠ j ∧ A i ⊆ D \ range f ∧ A j ⊆ D \ range f := by
  obtain ⟨F, hF, havoid, hJordan, hsides⟩ :=
    sphere_caps_exists_separating_oArc hS hsphere hn A hA hdis
  obtain ⟨e⟩ := hF
  let f : C(Circle, S) := ⟨fun z => (e z).val, continuous_subtype_val.comp e.continuous⟩
  have hf : range f = F := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (e z).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  exact ⟨f, Subtype.val_injective.comp e.injective, hf ▸ havoid, hf.symm ▸ hJordan,
    fun D hD hbD => hf.symm ▸ hsides D hD (hbD.trans hf)⟩

/-- The produced actual circle lies in any region containing the cap
complement. Every one of its actual disc sides contains two distinct
specified cap points, exactly as needed by the Jordan--Epstein criterion. -/
theorem sphere_caps_exists_separating_circle_in_region
    {S : Type} [TopologicalSpace S]
    (hS : IsClosedSurface S) (hsphere : IsSphere S)
    {n : ℕ} (hn : 4 ≤ n) (A : Fin n → Set S)
    (hA : ∀ i, IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (p : Fin n → S) (hp : ∀ i, p i ∈ A i)
    (Z : Set S) (hZ : (⋃ i, A i)ᶜ ⊆ Z) :
    ∃ f : C(Circle, Z), Function.Injective f ∧
      range ((ContinuousMap.subtypeVal Z).comp f) ⊆ (⋃ i, A i)ᶜ ∧
      SphereDiscAt S (range ((ContinuousMap.subtypeVal Z).comp f)) ∧
      ∀ D : Set S, IsClosedDisc D →
        discBd D = range ((ContinuousMap.subtypeVal Z).comp f) →
        ∃ i j : Fin n, i ≠ j ∧ p i ∈ D ∧ p j ∈ D := by
  obtain ⟨f, hf, havoid, hJordan, hsides⟩ :=
    sphere_caps_exists_separating_circle hS hsphere hn A hA hdis
  let fZ : C(Circle, Z) :=
    ⟨fun z => ⟨f z, hZ (havoid (mem_range_self z))⟩, f.continuous.subtype_mk _⟩
  have hmap : (ContinuousMap.subtypeVal Z).comp fZ = f := rfl
  refine ⟨fZ, (fun x y he => hf (congrArg Subtype.val he)), ?_, ?_, ?_⟩
  · rwa [hmap]
  · rwa [hmap]
  · intro D hD hbD
    rw [hmap] at hbD
    obtain ⟨i, j, hij, hi, hj⟩ := hsides D hD hbD
    exact ⟨i, j, hij, (hi (hp i)).1, (hj (hp j)).1⟩

end LowDimensionalTopology.Geometry.Surfaces
