/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

The circle isotopy is reused from the existing credited PaperLib
AlexanderSeam module (Google DeepMind formal-papers, e40841e338ca701766205118b02a9f4339ceef94).
Open-embedding extension and collar data use the credited Tau Ceti modules;
their original notices are retained in the imported source files.
-/
module

public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
public import LowDimensionalTopology.External.TauCeti.Topology.Homeomorph.Extend
public import LowDimensionalTopology.External.TauCeti.Topology.Homotopy.Isotopy.Basic
public import LowDimensionalTopology.External.TauCeti.Geometry.Manifold.Boundary.Collar.Global

/-! Positive boundary clocks extend through actual collars by an ambient
isotopy supported in their shallow part. All collar maps and original
boundary points are retained; no smoothness or QC conclusion is asserted. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti

/-- A genuine ambient isotopy supported over a closed part of an open
sheet extends by identity to the unchanged whole ambient space. -/
theorem exists_ambientIsotopy_extend_open_embedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (j : X → Y) (hj : IsOpenEmbedding j) (C : Set Y) (hC : IsClosed C)
    (hCj : C ⊆ range j) (Φ : AmbientIsotopy X)
    (hfix : ∀ t x, j x ∉ C → Φ.toContinuousMap (t, x) = x) :
    ∃ Ψ : AmbientIsotopy Y,
      (∀ t x, Ψ.toContinuousMap (t, j x) = j (Φ.toContinuousMap (t, x))) ∧
      ∀ t y, y ∉ C → Ψ.toContinuousMap (t, y) = y := by
  have hV : (range j)ᶜ ⊆ Cᶜ := fun y hy h => hy (hCj h)
  obtain ⟨F, hF, hFout⟩ := hj.exists_continuousMap_extend_id hC.isOpen_compl hV
    Φ.toContinuousMap hfix
  have hfixi : ∀ t x, j x ∉ C → Φ.symm.toContinuousMap (t, x) = x := by
    intro t x hx
    have h := Φ.symm_apply_apply_slice t x
    rw [hfix t x hx] at h
    exact h
  obtain ⟨G, hG, hGout⟩ := hj.exists_continuousMap_extend_id hC.isOpen_compl hV
    Φ.symm.toContinuousMap hfixi
  have hGF (t : I) (y : Y) : G (t, F (t, y)) = y := by
    by_cases hy : y ∈ range j
    · obtain ⟨x, rfl⟩ := hy
      rw [hF, hG, Φ.symm_apply_apply_slice]
    · have hyC : y ∉ C := fun h => hy (hCj h)
      rw [hFout t y hyC, hGout t y hyC]
  have hFG (t : I) (y : Y) : F (t, G (t, y)) = y := by
    by_cases hy : y ∈ range j
    · obtain ⟨x, rfl⟩ := hy
      rw [hG, hF, Φ.apply_symm_apply_slice]
    · have hyC : y ∉ C := fun h => hy (hCj h)
      rw [hGout t y hyC, hFout t y hyC]
  let E : (I × Y) ≃ₜ (I × Y) :=
    { toFun := fun p => (p.1, F p)
      invFun := fun p => (p.1, G p)
      left_inv := fun p => Prod.ext rfl (hGF p.1 p.2)
      right_inv := fun p => Prod.ext rfl (hFG p.1 p.2)
      continuous_toFun := continuous_fst.prodMk F.continuous
      continuous_invFun := continuous_fst.prodMk G.continuous }
  let Ψ : AmbientIsotopy Y :=
    { toContinuousMap := F
      isHomeomorph_total' := E.isHomeomorph
      map_zero_left' := by
        intro y
        by_cases hy : y ∈ range j
        · obtain ⟨x, rfl⟩ := hy
          exact (hF 0 x).trans (congrArg j (Φ.map_zero_left x))
        · exact hFout 0 y (fun h => hy (hCj h)) }
  exact ⟨Ψ, hF, hFout⟩

private def collarClockCutoff : C(Ico (0 : ℝ) 1, I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (1 - 2 * (t : ℝ)),
    continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val))⟩

private theorem collarClockCutoff_zero : collarClockCutoff ⟨0, by norm_num⟩ = 1 := by
  change Set.projIcc 0 1 zero_le_one (1 - 2 * (0 : ℝ)) = 1
  exact Set.projIcc_of_right_le zero_le_one (by norm_num)

private theorem collarClockCutoff_high (t : Ico (0 : ℝ) 1) (ht : 1 / 2 ≤ (t : ℝ)) :
    collarClockCutoff t = 0 := by
  change Set.projIcc 0 1 zero_le_one (1 - 2 * (t : ℝ)) = 0
  exact Set.projIcc_of_le_left zero_le_one (by linarith)

private def collarClockTime (s : I) (t : Ico (0 : ℝ) 1) : I :=
  ⟨(s : ℝ) * (collarClockCutoff t : ℝ), mul_nonneg s.property.1 (collarClockCutoff t).property.1,
    by nlinarith [s.property.1, s.property.2, (collarClockCutoff t).property.1,
      (collarClockCutoff t).property.2]⟩

private theorem continuous_collarClockTime :
    Continuous (fun p : I × Ico (0 : ℝ) 1 => collarClockTime p.1 p.2) := by
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp (collarClockCutoff.continuous.comp continuous_snd))).subtype_mk _

private theorem collarClockTime_zero_left (t : Ico (0 : ℝ) 1) : collarClockTime 0 t = 0 :=
  Subtype.ext (by simp [collarClockTime])

private theorem collarClockTime_zero_right (s : I) : collarClockTime s ⟨0, by norm_num⟩ = s := by
  apply Subtype.ext
  change (s : ℝ) * (collarClockCutoff ⟨0, by norm_num⟩ : ℝ) = s
  rw [collarClockCutoff_zero]
  simp only [Icc.coe_one, mul_one]

private theorem collarClockTime_high (s : I) (t : Ico (0 : ℝ) 1) (ht : 1 / 2 ≤ (t : ℝ)) :
    collarClockTime s t = 0 := by
  apply Subtype.ext
  change (s : ℝ) * (collarClockCutoff t : ℝ) = 0
  rw [collarClockCutoff_high t ht]
  simp only [Icc.coe_zero, mul_zero]

private def collarCoordinateIsotopy {N : Type*} [TopologicalSpace N] (Φ : AmbientIsotopy N) :
    AmbientIsotopy (N × Ico (0 : ℝ) 1) := by
  let F : C(I × (N × Ico (0 : ℝ) 1), N × Ico (0 : ℝ) 1) :=
    ⟨fun p => (Φ.toContinuousMap (collarClockTime p.1 p.2.2, p.2.1), p.2.2),
      (Φ.toContinuousMap.continuous.comp
        ((continuous_collarClockTime.comp (continuous_fst.prodMk continuous_snd.snd)).prodMk
          continuous_snd.fst)).prodMk continuous_snd.snd⟩
  let G : C(I × (N × Ico (0 : ℝ) 1), N × Ico (0 : ℝ) 1) :=
    ⟨fun p => (Φ.symm.toContinuousMap (collarClockTime p.1 p.2.2, p.2.1), p.2.2),
      (Φ.symm.toContinuousMap.continuous.comp
        ((continuous_collarClockTime.comp (continuous_fst.prodMk continuous_snd.snd)).prodMk
          continuous_snd.fst)).prodMk continuous_snd.snd⟩
  let E : (I × (N × Ico (0 : ℝ) 1)) ≃ₜ (I × (N × Ico (0 : ℝ) 1)) :=
    { toFun := fun p => (p.1, F p)
      invFun := fun p => (p.1, G p)
      left_inv := fun p => Prod.ext rfl (Prod.ext (Φ.symm_apply_apply_slice _ _) rfl)
      right_inv := fun p => Prod.ext rfl (Prod.ext (Φ.apply_symm_apply_slice _ _) rfl)
      continuous_toFun := continuous_fst.prodMk F.continuous
      continuous_invFun := continuous_fst.prodMk G.continuous }
  exact { toContinuousMap := F
          isHomeomorph_total' := E.isHomeomorph
          map_zero_left' := fun p => by
            change (Φ.toContinuousMap (collarClockTime 0 p.2, p.1), p.2) = p
            rw [collarClockTime_zero_left, Φ.map_zero_left] }

private theorem collarCoordinateIsotopy_zero_depth {N : Type*} [TopologicalSpace N]
    (Φ : AmbientIsotopy N) (s : I) (x : N) :
    (collarCoordinateIsotopy Φ).toContinuousMap (s, (x, ⟨0, by norm_num⟩)) =
      (Φ.toContinuousMap (s, x), ⟨0, by norm_num⟩) := by
  change (Φ.toContinuousMap (collarClockTime s ⟨0, by norm_num⟩, x), (⟨0, by norm_num⟩ : Ico (0 : ℝ) 1)) = _
  rw [collarClockTime_zero_right]

private theorem collarCoordinateIsotopy_high {N : Type*} [TopologicalSpace N]
    (Φ : AmbientIsotopy N) (s : I) (p : N × Ico (0 : ℝ) 1) (hp : 1 / 2 ≤ (p.2 : ℝ)) :
    (collarCoordinateIsotopy Φ).toContinuousMap (s, p) = p := by
  change (Φ.toContinuousMap (collarClockTime s p.2, p.1), p.2) = p
  rw [collarClockTime_high s p.2 hp, Φ.map_zero_left]

/-- An arbitrary actual compact boundary isotopy extends through its
actual collar, fixes all points outside that collar at every time, and
fixes every collar point of depth at least one half. -/
theorem exists_collar_supported_ambientIsotopy
    {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [CompactSpace N]
    (f : N → M) (c : N × Ico (0 : ℝ) 1 → M) (hc : IsCollar f c) (Φ : AmbientIsotopy N) :
    ∃ Ψ : AmbientIsotopy M,
      (∀ t x, Ψ.toContinuousMap (t, f x) = f (Φ.toContinuousMap (t, x))) ∧
      (∀ t x, x ∉ range c → Ψ.toContinuousMap (t, x) = x) ∧
      ∀ t p, 1 / 2 ≤ (p.2 : ℝ) → Ψ.toContinuousMap (t, c p) = c p := by
  let C := c '' {p : N × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ 1 / 2}
  have hC : IsClosed C := (hc.isCompact_image_le (by norm_num : (1 / 2 : ℝ) < 1)).isClosed
  have hCj : C ⊆ range c := image_subset_range _ _
  have hfix (t : I) (p : N × Ico (0 : ℝ) 1) (hp : c p ∉ C) :
      (collarCoordinateIsotopy Φ).toContinuousMap (t, p) = p := by
    exact collarCoordinateIsotopy_high Φ t p (le_of_lt (not_le.mp (fun h => hp ⟨p, h, rfl⟩)))
  obtain ⟨Ψ, hΨ, hΨout⟩ := exists_ambientIsotopy_extend_open_embedding c hc.isOpenEmbedding C hC hCj
    (collarCoordinateIsotopy Φ) hfix
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · intro t x
    rw [← hc.apply_zero x, hΨ, collarCoordinateIsotopy_zero_depth, hc.apply_zero]
  · intro t x hx
    exact hΨout t x (fun h => hx (hCj h))
  · intro t p hp
    rw [hΨ, collarCoordinateIsotopy_high Φ t p hp]

/-- A degree-one circle clock extends through its actual collar by an
ambient isotopy, fixed outside the collar and throughout its deep half. -/
theorem exists_circle_collar_clock_isotopy
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (f : Circle → M) (c : Circle × Ico (0 : ℝ) 1 → M) (hc : IsCollar f c)
    (h : Circle ≃ₜ Circle) (hdeg : Homeomorph.circleOrientationHom h = 1) :
    ∃ Ψ : AmbientIsotopy M,
      (∀ x, Ψ.finalHomeomorph (f x) = f (h x)) ∧
      (∀ t x, x ∉ range c → Ψ.toContinuousMap (t, x) = x) ∧
      ∀ t p, 1 / 2 ≤ (p.2 : ℝ) → Ψ.toContinuousMap (t, c p) = c p := by
  obtain ⟨Φ, hΦ⟩ := Homeomorph.exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one h hdeg
  obtain ⟨Ψ, hb, hout, hdeep⟩ := exists_collar_supported_ambientIsotopy f c hc Φ
  refine ⟨Ψ, ?_, hout, hdeep⟩
  intro x
  rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, hb]
  apply congrArg f
  simpa only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] using
    congrArg (fun e : Circle ≃ₜ Circle => e x) hΦ

/-- Three arbitrary positive boundary clocks on three actual disjoint
collars are corrected independently by ONE ambient isotopy. Every original
boundary label and point is retained, including later self-gluing labels. -/
theorem exists_three_disjoint_circle_collar_clock_isotopy
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (f : Fin 3 → Circle → M) (c : Fin 3 → Circle × Ico (0 : ℝ) 1 → M)
    (hc : ∀ i, IsCollar (f i) (c i))
    (hdis : Pairwise (fun i j : Fin 3 => Disjoint (range (c i)) (range (c j))))
    (h : Fin 3 → Circle ≃ₜ Circle) (hdeg : ∀ i, Homeomorph.circleOrientationHom (h i) = 1) :
    ∃ Ψ : AmbientIsotopy M,
      (∀ i x, Ψ.finalHomeomorph (f i x) = f i (h i x)) ∧
      (∀ t x, x ∉ ⋃ i, range (c i) → Ψ.toContinuousMap (t, x) = x) ∧
      ∀ i t p, 1 / 2 ≤ (p.2 : ℝ) → Ψ.toContinuousMap (t, c i p) = c i p := by
  classical
  have hex (i : Fin 3) := exists_circle_collar_clock_isotopy (f i) (c i) (hc i) (h i) (hdeg i)
  choose Φ hb hout hdeep using hex
  have hother (i j : Fin 3) (hij : i ≠ j) (t : I) (p : Circle × Ico (0 : ℝ) 1) :
      (Φ j).toContinuousMap (t, c i p) = c i p := by
    apply hout j t (c i p)
    intro hj
    exact disjoint_left.mp (hdis hij) (mem_range_self p) hj
  have hotherBoundary (i j : Fin 3) (hij : i ≠ j) (x : Circle) :
      (Φ j).finalHomeomorph (f i x) = f i x := by
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, ← (hc i).apply_zero x]
    exact hother i j hij 1 (x, ⟨0, by norm_num⟩)
  let Ψ := ((Φ 0).trans (Φ 1)).trans (Φ 2)
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · intro i x
    simp only [Ψ, AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply]
    fin_cases i
    · change (Φ 2).finalHomeomorph ((Φ 1).finalHomeomorph ((Φ 0).finalHomeomorph (f 0 x))) = _
      rw [hb 0 x, hotherBoundary 0 1 (by decide), hotherBoundary 0 2 (by decide)]
      rfl
    · change (Φ 2).finalHomeomorph ((Φ 1).finalHomeomorph ((Φ 0).finalHomeomorph (f 1 x))) = _
      rw [hotherBoundary 1 0 (by decide), hb 1 x, hotherBoundary 1 2 (by decide)]
      rfl
    · change (Φ 2).finalHomeomorph ((Φ 1).finalHomeomorph ((Φ 0).finalHomeomorph (f 2 x))) = _
      rw [hotherBoundary 2 0 (by decide), hotherBoundary 2 1 (by decide), hb 2 x]
      rfl
  · intro t x hx
    have hx' (i : Fin 3) : x ∉ range (c i) := fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)
    simp only [Ψ, AmbientIsotopy.trans_apply]
    rw [hout 0 t x (hx' 0), hout 1 t x (hx' 1), hout 2 t x (hx' 2)]
  · intro i t p hp
    simp only [Ψ, AmbientIsotopy.trans_apply]
    fin_cases i
    · change (Φ 2).toContinuousMap
        (t, (Φ 1).toContinuousMap (t, (Φ 0).toContinuousMap (t, c 0 p))) = c 0 p
      rw [hdeep 0 t p hp, hother 0 1 (by decide), hother 0 2 (by decide)]
    · change (Φ 2).toContinuousMap
        (t, (Φ 1).toContinuousMap (t, (Φ 0).toContinuousMap (t, c 1 p))) = c 1 p
      rw [hother 1 0 (by decide), hdeep 1 t p hp, hother 1 2 (by decide)]
    · change (Φ 2).toContinuousMap
        (t, (Φ 1).toContinuousMap (t, (Φ 0).toContinuousMap (t, c 2 p))) = c 2 p
      rw [hother 2 0 (by decide), hother 2 1 (by decide), hdeep 2 t p hp]

/-- The same correction retains the original boundary parameter type.
Only the orientation test is transported to `Circle`; neither the actual
collar nor any boundary clock is replaced. -/
theorem exists_three_disjoint_collar_clock_isotopy
    {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N]
    (e : N ≃ₜ Circle) (f : Fin 3 → N → M)
    (c : Fin 3 → N × Ico (0 : ℝ) 1 → M)
    (hc : ∀ i, IsCollar (f i) (c i))
    (hdis : Pairwise (fun i j : Fin 3 => Disjoint (range (c i)) (range (c j))))
    (h : Fin 3 → N ≃ₜ N)
    (hdeg : ∀ i, Homeomorph.circleOrientationHom (e.symm.trans ((h i).trans e)) = 1) :
    ∃ Ψ : AmbientIsotopy M,
      (∀ i x, Ψ.finalHomeomorph (f i x) = f i (h i x)) ∧
      (∀ t x, x ∉ ⋃ i, range (c i) → Ψ.toContinuousMap (t, x) = x) ∧
      ∀ i t p, 1 / 2 ≤ (p.2 : ℝ) → Ψ.toContinuousMap (t, c i p) = c i p := by
  let f' (i : Fin 3) := f i ∘ e.symm
  let c' (i : Fin 3) := c i ∘ Prod.map e.symm id
  have hc' (i : Fin 3) : IsCollar (f' i) (c' i) := (hc i).comp_homeomorph e.symm
  have hrange (i : Fin 3) : range (c' i) = range (c i) := by
    apply Subset.antisymm
    · rintro _ ⟨p, rfl⟩
      exact mem_range_self (Prod.map e.symm id p)
    · rintro _ ⟨p, rfl⟩
      refine ⟨(e p.1, p.2), ?_⟩
      change c i (e.symm (e p.1), p.2) = c i p
      rw [e.symm_apply_apply]
  have hdis' : Pairwise (fun i j : Fin 3 => Disjoint (range (c' i)) (range (c' j))) := by
    intro i j hij
    simpa only [hrange] using hdis hij
  obtain ⟨Ψ, hb, hout, hdeep⟩ := exists_three_disjoint_circle_collar_clock_isotopy
    f' c' hc' hdis' (fun i => e.symm.trans ((h i).trans e)) hdeg
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · intro i x
    simpa only [f', Function.comp_apply, Homeomorph.trans_apply, e.symm_apply_apply] using hb i (e x)
  · intro t x hx
    apply hout t x
    simpa only [hrange] using hx
  · intro i t p hp
    have hh := hdeep i t (e p.1, p.2) hp
    simpa only [c', Function.comp_apply, Prod.map_apply, id_eq, e.symm_apply_apply] using hh

/-- The period-one additive circle used by the original cuff clocks is
kept literally, with its three independently specified degree-one changes. -/
theorem exists_three_disjoint_addCircle_collar_clock_isotopy
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (f : Fin 3 → AddCircle (1 : ℝ) → M)
    (c : Fin 3 → AddCircle (1 : ℝ) × Ico (0 : ℝ) 1 → M)
    (hc : ∀ i, IsCollar (f i) (c i))
    (hdis : Pairwise (fun i j : Fin 3 => Disjoint (range (c i)) (range (c j))))
    (h : Fin 3 → AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ))
    (hdeg : ∀ i, Homeomorph.circleOrientationHom
      ((AddCircle.homeomorphCircle one_ne_zero).symm.trans
        ((h i).trans (AddCircle.homeomorphCircle one_ne_zero))) = 1) :
    ∃ Ψ : AmbientIsotopy M,
      (∀ i x, Ψ.finalHomeomorph (f i x) = f i (h i x)) ∧
      (∀ t x, x ∉ ⋃ i, range (c i) → Ψ.toContinuousMap (t, x) = x) ∧
      ∀ i t p, 1 / 2 ≤ (p.2 : ℝ) → Ψ.toContinuousMap (t, c i p) = c i p :=
  exists_three_disjoint_collar_clock_isotopy
    (AddCircle.homeomorphCircle one_ne_zero) f c hc hdis h hdeg

end LowDimensionalTopology.Geometry.Surfaces
