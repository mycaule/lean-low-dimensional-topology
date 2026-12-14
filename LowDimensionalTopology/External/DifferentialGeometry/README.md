# Narrow reuse: compact fundamental groups

Source: [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry),
revision `13c41a632efb8fbf93101c8a20f2a9214ab33240`, Apache-2.0; the original
[LICENSE](LICENSE) and Bennett Chow / OpenAI attribution are retained. The upstream
toolchain is Lean 4.35.0-rc3; this port is checked with the administrator's Lean 4.36.0.

Only these source declarations and proofs are reused; no dependency checkout or build
is imported. The five finite-generation source files are consolidated:

- `DifferentialGeometry/Topology/FundamentalGroup/FiniteGeneration/FiniteLocalCover.lean`
- `DifferentialGeometry/Topology/FundamentalGroup/FiniteGeneration/CoverSubdivision.lean`
- `DifferentialGeometry/Topology/FundamentalGroup/FiniteGeneration/FiniteCoverGroups.lean`
- `DifferentialGeometry/Topology/FundamentalGroup/FiniteGeneration/CoverConnectors.lean`
- `DifferentialGeometry/Topology/FundamentalGroup/FiniteGeneration/CompactFundamentalGroup.lean`

Selected supporting definitions come from:

- `DifferentialGeometry/Topology/VanKampen/Subdivision.lean`: standard partition times,
  subpaths and the genuine concatenation homotopy class.
- `DifferentialGeometry/Topology/VanKampen/CoveredPath.lean`: the partition mesh bound.
- `DifferentialGeometry/Topology/VanKampen/FullGroupoid.lean`: actual subtype inclusion.
- `DifferentialGeometry/Topology/VanKampen/TorsionFreeCover.lean`: conjugation functor.

Port changes are explicit imports and module visibility, declaration-scoped transparency,
`dite_eq_left`, and the current Mathlib `End.of` / fundamental-group arrow wrappers.
A small explicit range-restricted path replaces the broader upstream local path API.
The group operation and path-composition order are unchanged.

The final contract is the actual `Group.FG (FundamentalGroup X x)` for a compact metric,
strongly locally contractible, path connected space, or a compact finite-dimensional
normed charted space. The finite cover and finite path generators are constructed.
This result alone does not declare a punctured closed surface compact.

The consolidated source passed strict administrator Lean 4.36.0 with no diagnostics;
root independently reviewed the complete statements and proofs. Central compilation
and the complete private/generated axiom audit are recorded by the project integrator.
