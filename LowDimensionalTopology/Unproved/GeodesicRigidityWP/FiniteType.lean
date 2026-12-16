module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.FiniteType
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Farey

/-!
# Classical finite-type inputs for Weil–Petersson rigidity

These propositions provide no proofs. Each one is an explicit parameter of
the conditional results. They concern the actual labelled WP presentations.
-/

@[expose] public section

open scoped Manifold ContDiff
open LowDimensionalTopology.Geometry.GeodesicRigidityWP

namespace LowDimensionalTopology.Unproved.GeodesicRigidityWP

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T]

/-- Bers (1981), Sections 2 and 6. The dimension is real, and the arithmetic
is written without truncated subtraction. -/
def BersFiniteType {g n : ℕ} (_W : WP E T g n) : Prop :=
  ConnectedSpace T ∧ Module.finrank ℝ E + 6 = 2 * (3 * g + n)

/-- Brock–Margalit (2007), Sections 3.1 and 3.2 on Farey edges.
Only the once-punctured torus is needed. No scale comparison with a second
surface, or even a value of the edge length, is prescribed here. -/
def BrockMargalitFarey (_W : WP E T 1 1) : Prop :=
  Nonempty (FareyLengths T)

end LowDimensionalTopology.Unproved.GeodesicRigidityWP
