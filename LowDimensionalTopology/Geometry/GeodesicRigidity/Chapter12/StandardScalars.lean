module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter12.LocalAdditiveMobiusCover
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Connected.Clopen

public section

open Set Filter
open scoped MatrixGroups Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

private noncomputable def countableSlopeRing (B : ℝ →+ ℝ) : Subring (ℝ × ℝ) where
  carrier := {p | (range fun x : ℝ ↦ B (p.1 * x) - p.2 * B x).Countable}
  zero_mem' := by
    change (range fun x : ℝ ↦ B (0 * x) - 0 * B x).Countable
    simp
  one_mem' := by
    change (range fun x : ℝ ↦ B (1 * x) - 1 * B x).Countable
    simp
  add_mem' := by
    rintro ⟨a, c⟩ ⟨b, d⟩ ha hb
    change (range fun x : ℝ ↦ B (a * x) - c * B x).Countable at ha
    change (range fun x : ℝ ↦ B (b * x) - d * B x).Countable at hb
    change (range fun x : ℝ ↦ B ((a + b) * x) - (c + d) * B x).Countable
    refine (ha.image2 hb (fun u v : ℝ ↦ u + v)).mono ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, ?_⟩
    simp only [add_mul, map_add]
    ring
  neg_mem' := by
    rintro ⟨a, c⟩ ha
    change (range fun x : ℝ ↦ B (a * x) - c * B x).Countable at ha
    change (range fun x : ℝ ↦ B (-a * x) - -c * B x).Countable
    refine (ha.image fun u : ℝ ↦ -u).mono ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    simp only [neg_mul, map_neg]
    ring
  mul_mem' := by
    rintro ⟨a, c⟩ ⟨b, d⟩ ha hb
    change (range fun x : ℝ ↦ B (a * x) - c * B x).Countable at ha
    change (range fun x : ℝ ↦ B (b * x) - d * B x).Countable at hb
    change (range fun x : ℝ ↦ B ((a * b) * x) - (c * d) * B x).Countable
    refine (hb.image2 ha (fun u v : ℝ ↦ c * u + v)).mono ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨_, ⟨x, rfl⟩, _, ⟨b * x, rfl⟩, ?_⟩
    simp only [mul_assoc]
    ring

theorem countable_standard_scalar_error_of_slopes_near_one (B : ℝ →+ ℝ)
    (hB : Function.Injective B)
    (hnear : ∀ᶠ a : ℝ in 𝓝 1, ∃ c : ℝ, (range fun x : ℝ ↦ B (a * x) - c * B x).Countable)
    (a : ℝ) : (range fun x : ℝ ↦ B (a * x) - a * B x).Countable := by
  let S := countableSlopeRing B
  let f : S →+* ℝ := (RingHom.fst ℝ ℝ).comp S.subtype
  have hnhds : (f.range.toAddSubgroup : Set ℝ) ∈ 𝓝 (1 : ℝ) := by
    filter_upwards [hnear] with t ht
    obtain ⟨c, hc⟩ := ht
    exact (RingHom.mem_range (f := f)).mpr ⟨⟨(t, c), hc⟩, rfl⟩
  have hopen := f.range.toAddSubgroup.isOpen_of_mem_nhds hnhds
  have hclopen : IsClopen (f.range.toAddSubgroup : Set ℝ) :=
    ⟨f.range.toAddSubgroup.isClosed_of_isOpen hopen, hopen⟩
  have hall := hclopen.eq_univ ⟨0, f.range.toAddSubgroup.zero_mem⟩
  have hsurj : Function.Surjective f := by
    intro t
    apply (RingHom.mem_range (f := f)).mp
    change t ∈ (f.range.toAddSubgroup : Set ℝ)
    exact hall.symm ▸ mem_univ t
  have hinj : Function.Injective f := by
    rintro ⟨⟨t, c⟩, hc⟩ ⟨⟨u, d⟩, hd⟩ he
    change t = u at he
    subst u
    exact Subtype.ext (Prod.ext rfl (eq_of_countable_slope_errors B hB t hc hd))
  let e := RingEquiv.ofBijective f ⟨hinj, hsurj⟩
  let slope : ℝ →+* ℝ := ((RingHom.snd ℝ ℝ).comp S.subtype).comp e.symm.toRingHom
  have hfst : (e.symm a).1.1 = a := e.apply_symm_apply a
  have hsnd : (e.symm a).1.2 = a := Real.ringHom_apply slope a
  have h := (e.symm a).2
  change (range fun x : ℝ ↦ B ((e.symm a).1.1 * x) - (e.symm a).1.2 * B x).Countable at h
  simpa only [hfst, hsnd] using h

theorem exists_additive_scalar_error_of_local_mobius_scalings (B : ℝ →+ ℝ)
    (hB : Function.Injective B) {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty)
    (hcover : ∀ᶠ t : ℝ in 𝓝 1, ∃ M : ℕ → PGL(2, ℝ), ∀ x ∈ J,
      ∃ i, M i • (B x : OnePoint ℝ) = (B (t * x) : OnePoint ℝ)) (a : ℝ) :
    ∃ E : ℝ →+ ℝ, (range E).Countable ∧ ∀ x : ℝ, B (a * x) = a * B x + E x := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 1, ∃ c : ℝ,
      (range fun x : ℝ ↦ B (t * x) - c * B x).Countable := by
    filter_upwards [hcover, eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht ht₀
    obtain ⟨M, hM⟩ := ht
    obtain ⟨c, hc, _⟩ := existsUnique_slope_of_local_additive_mobius_cover B hB ht₀ hJ hne M hM
    exact ⟨c, hc.2⟩
  let m := AddMonoidHom.mulLeft a
  refine ⟨B.comp m - m.comp B, countable_standard_scalar_error_of_slopes_near_one B hB hnear a, ?_⟩
  intro x
  change B (a * x) = a * B x + (B (a * x) - a * B x)
  ring

@[expose] noncomputable def scalingGL (u : ℝˣ) : GL (Fin 2) ℝ where
  val := !![(u : ℝ), 0; 0, 1]
  inv := !![((u⁻¹ : ℝˣ) : ℝ), 0; 0, 1]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp

theorem continuous_scalingGL : Continuous scalingGL := by
  apply Units.continuous_iff.mpr
  constructor <;> refine continuous_matrix fun i j ↦ ?_
  · fin_cases i <;> fin_cases j
    · exact Units.continuous_val
    all_goals exact continuous_const
  · fin_cases i <;> fin_cases j
    · exact Units.continuous_coe_inv
    all_goals exact continuous_const

theorem exists_additive_scalar_error_of_local_projective_conjugacy (B : ℝ →+ ℝ)
    (hB : Function.Injective B) {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty)
    (hconj : ∀ᶠ g : GL (Fin 2) ℝ in 𝓝 1, ∃ M : ℕ → PGL(2, ℝ),
      ∀ x ∈ J, ∀ y : ℝ, g • (x : OnePoint ℝ) = (y : OnePoint ℝ) →
        ∃ i, M i • (B x : OnePoint ℝ) = (B y : OnePoint ℝ)) (a : ℝ) :
    ∃ E : ℝ →+ ℝ, (range E).Countable ∧ ∀ x : ℝ, B (a * x) = a * B x + E x := by
  refine exists_additive_scalar_error_of_local_mobius_scalings B hB hJ hne ?_ a
  have hmap : Filter.map (Units.val : ℝˣ → ℝ) (𝓝 (1 : ℝˣ)) = 𝓝 (1 : ℝ) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).map_nhds_eq (1 : ℝˣ)
  rw [← hmap, Filter.eventually_map]
  have hone : scalingGL 1 = 1 := Units.ext Matrix.one_fin_two.symm
  have hlim := continuous_scalingGL.tendsto' 1 1 hone
  filter_upwards [hlim.eventually hconj] with u hu
  obtain ⟨M, hM⟩ := hu
  refine ⟨M, fun x hx ↦ hM x hx ((u : ℝ) * x) ?_⟩
  rw [OnePoint.smul_some_eq_ite]
  simp [scalingGL]

theorem exists_affine_projective_branches_of_scalar_error (B E : ℝ →+ ℝ)
    {a : ℝ} (ha : a ≠ 0) (hE : (range E).Countable)
    (herror : ∀ x : ℝ, B (a * x) = a * B x + E x) (b : ℝ) :
    ∃ M : ℕ → PGL(2, ℝ),
      (∀ i, ∃ d : ℝ, ∀ y : ℝ, M i • (y : OnePoint ℝ) = ((a * y + d : ℝ) : OnePoint ℝ)) ∧
      ∀ x : ℝ, ∃ i, M i • (B x : OnePoint ℝ) = (B (a * x + b) : OnePoint ℝ) := by
  let G (d : ℝ) : PGL(2, ℝ) := Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, d; 0, 1] (by simpa using ha))
  have hG (d y : ℝ) : G d • (y : OnePoint ℝ) = ((a * y + d : ℝ) : OnePoint ℝ) := by
    simp [G, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  obtain ⟨e, he⟩ := hE.exists_eq_range (Set.range_nonempty E)
  refine ⟨fun i ↦ G (e i + B b), fun i ↦ ⟨_, hG _⟩, fun x ↦ ?_⟩
  have hx : E x ∈ range e := he ▸ Set.mem_range_self (f := E) x
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, ?_⟩
  rw [hG, hi, map_add, herror x, add_assoc]

end LowDimensionalTopology.Geometry.GeodesicRigidity
