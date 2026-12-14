module

public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CyclicStringExactness
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.AlternatingDoldObstruction

/-! The Dold obstruction with the literal cyclic based-string target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Auxiliary

/-- Chain boundaries and augmentation are supplied by the actual string
complex. The cyclic target exactness and finite alternating obstruction are proved. -/
theorem cyclicString_no_augmented_sequence (n p : ℕ) [NeZero p] [Nontrivial (ZMod p)]
    (d : ℕ → CyclicStringChains n p →ₗ[ZMod p] CyclicStringChains n p)
    (aug : CyclicStringChains n p →ₗ[ZMod p] ZMod p)
    (hdd : ∀ i, (d i).comp (d (i + 1)) = 0)
    (had : aug.comp (d 0) = 0)
    (hdo : ∀ e i, (d i).comp (cyclicStringOp n p e) = (cyclicStringOp n p e).comp (d i))
    (hao : ∀ e, aug.comp (cyclicStringOp n p e) = 0)
    (D : ℕ) (y : ℕ → CyclicStringChains n p) (haug : aug (y 0) = 1)
    (hdiff : ∀ i, i ≤ D → d i (y (i + 1)) = cyclicStringOp n p (i : ZMod 2) (y i))
    (htop : y (D + 1) = 0) : False := by
  let L : AlternatingAugmentedComplex (k := ZMod p) (fun _ : ℕ => CyclicStringChains n p) :=
    { d := d
      aug := aug
      op := fun e _ => cyclicStringOp n p e
      d_comp_d := hdd
      aug_comp_d := had
      d_comp_op := hdo
      aug_comp_op := hao }
  exact L.no_augmented_sequence D (fun e _ _ => cyclicStringOp_exact n p e) y haug hdiff htop

end LowDimensionalTopology.Geometry.Auxiliary
