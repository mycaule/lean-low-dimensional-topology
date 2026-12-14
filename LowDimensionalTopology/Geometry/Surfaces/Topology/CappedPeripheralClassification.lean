module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.CappedPeripheralGenus
public import LowDimensionalTopology.Geometry.Surfaces.Topology.CappedSpherePeripheralCount

/-! Actual cap-valued representatives suffice to classify a finite capped
surface, including loops peripheral to cusp ends before truncation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface

/-- Essential circles represented inside individual actual caps force the
same capped surface to have genus zero. -/
theorem capped_genus_eq_zero_of_cap_peripheral_simple_circles
    {N W : Type} [TopologicalSpace N] [TopologicalSpace W] [ConnectedSpace W]
    {g : ℕ} (hgenus : HasTopologicalGenus W g)
    (hW : GraphMinor.Surface.IsClosedSurface W) (n : ℕ) (A : Fin n → Set W)
    (hA : ∀ i, GraphMinor.Surface.IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (U : Set N) (E : U ≃ₜ ↥((⋃ i, A i)ᶜ)) (F : C(N, W))
    (hF : ∀ x : U, F x.val = (E x).val)
    (hperipheral : ∀ c : EssentialSimpleCircle N, range c.val ⊆ U →
      ∃ d : C(Circle, N), c.val.Homotopic d ∧ ∃ i, range (F.comp d) ⊆ A i) : g = 0 := by
  by_contra hzero
  have hg : 0 < g := Nat.pos_of_ne_zero hzero
  obtain ⟨cW, hcW⟩ := hgenus.exists_essential_circle_avoiding_caps hg hW n A hA hdis
  let cCap : C(Circle, ↥((⋃ i, A i)ᶜ)) :=
    ⟨fun z => ⟨cW.val z, hcW (mem_range_self z)⟩, cW.val.continuous.subtype_mk _⟩
  let cU : C(Circle, U) := ⟨fun z => E.symm (cCap z), E.symm.continuous.comp cCap.continuous⟩
  let cN : C(Circle, N) := (ContinuousMap.subtypeVal U).comp cU
  have hFc : F.comp cN = cW.val := by
    ext z
    exact (hF (cU z)).trans (congrArg Subtype.val (E.apply_symm_apply (cCap z)))
  have hinj : Function.Injective cN := by
    intro x y hxy
    apply cW.property.1
    rw [← hFc]
    exact congrArg F hxy
  have hnon : ¬ cN.Nullhomotopic := by
    intro hn
    have hh := hn.comp_right F
    rw [hFc] at hh
    exact cW.property.2 hh
  let c : EssentialSimpleCircle N := ⟨cN, hinj, hnon⟩
  have hcU : range c.val ⊆ U := by
    rintro _ ⟨z, rfl⟩
    exact (cU z).property
  obtain ⟨d, hcd, i, hi⟩ := hperipheral c hcU
  let fD : C(Circle, A i) := ⟨fun z => ⟨F (d z), hi (mem_range_self z)⟩,
    (F.continuous.comp d.continuous).subtype_mk _⟩
  let : ContractibleSpace (A i) := closedDisc_contractibleSpace (hA i)
  have hnull : (F.comp d).Nullhomotopic :=
    ((id_nullhomotopic (A i)).comp_left fD).comp_right (ContinuousMap.subtypeVal (A i))
  obtain ⟨x, hx⟩ := hnull
  have hnullc : (F.comp cN).Nullhomotopic :=
    ⟨x, ((ContinuousMap.Homotopic.refl F).comp hcd).trans hx⟩
  rw [hFc] at hnullc
  exact cW.property.2 hnullc


/-- On the same actual capped sphere, cap-valued peripheral representatives
exclude four or more marked ends. -/
theorem capped_sphere_cap_count_le_three_of_cap_peripheral_simple_circles
    {N W : Type} [TopologicalSpace N] [TopologicalSpace W]
    (hW : IsClosedSurface W) (hsphere : IsSphere W)
    (n : ℕ) (A : Fin n → Set W)
    (hA : ∀ i, IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (p : Fin n → W) (hp : ∀ i, p i ∈ A i)
    (U : Set N) (E : U ≃ₜ ↥((⋃ i, A i)ᶜ)) (F : C(N, W))
    (hFemb : IsEmbedding F) (hmiss : ∀ i, p i ∉ range F)
    (hF : ∀ x : U, F x.val = (E x).val)
    (hperipheral : ∀ c : EssentialSimpleCircle N, range c.val ⊆ U →
      ∃ d : C(Circle, N), c.val.Homotopic d ∧ ∃ i, range (F.comp d) ⊆ A i) : n ≤ 3 := by
  by_contra hcount
  have hn : 4 ≤ n := by omega
  have hZ : (⋃ i, A i)ᶜ ⊆ range F := by
    intro x hx
    let u := E.symm ⟨x, hx⟩
    exact ⟨u.val, (hF u).trans (congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩))⟩
  obtain ⟨cZ, havoid, hnonperipheral⟩ :=
    sphere_caps_exists_essential_nonperipheral_circle hW hsphere hn A hA hdis p hp (range F) hZ hmiss
  let G : N ≃ₜ range F := hFemb.toHomeomorph
  let c := cZ.mapHomeomorph G.symm
  have hGc : (ContinuousMap.ofClass G).comp c.val = cZ.val := by
    apply ContinuousMap.ext
    intro z
    exact G.apply_symm_apply (cZ.val z)
  have hcU : range c.val ⊆ U := by
    rintro _ ⟨z, rfl⟩
    have hval : F (c.val z) = (cZ.val z).val :=
      congrArg Subtype.val (congrArg (fun k : C(Circle, range F) => k z) hGc)
    have hcap : F (c.val z) ∈ (⋃ i, A i)ᶜ :=
      hval.symm ▸ havoid (mem_range_self z)
    let u := E.symm ⟨F (c.val z), hcap⟩
    have hu : F u.val = F (c.val z) :=
      (hF u).trans (congrArg Subtype.val (E.apply_symm_apply ⟨F (c.val z), hcap⟩))
    exact hFemb.injective hu ▸ u.property
  obtain ⟨d, hcd, i, hi⟩ := hperipheral c hcU
  let dZ : C(Circle, range F) := (ContinuousMap.ofClass G).comp d
  have hdZ : ∀ z, (dZ z).val ∈ A i := fun z => hi (mem_range_self z)
  have hhom : cZ.val.Homotopic dZ := by
    have hh := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass G)).comp hcd
    rwa [hGc] at hh
  exact hnonperipheral i dZ hdZ hhom


end LowDimensionalTopology.Geometry.Surfaces
