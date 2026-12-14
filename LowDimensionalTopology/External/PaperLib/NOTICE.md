# PaperLib: standard pants, Baer isotopy, and simple crossing curves

This directory contains adapted source from
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers),
commit [`e40841e338ca701766205118b02a9f4339ceef94`](https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94).
The original authors are the PaperLib contributors; original per-file copyright,
author, and mathematical reference comments are retained. The complete upstream
Apache-2.0 license is provided in [LICENSE](LICENSE).

The entrypoints are `Topology/SurfaceMappingClass/HyperbolicPants.lean`,
`BaerIsotopy.lean`, `PolygonQuotientModel.lean`, and the simultaneous multicurve
straightening modules. The 2026-12-09 continuation adds
`LowDimTopology/MappingClassGroup/SimpleCurveIntersection.lean` and its actual
source dependencies: the theorem constructs simple axes crossing every
nontrivial surface-group element. The project separately constructs actual
once-traversed circles and checks their original free-class meaning.
Their actual source dependency
closure is listed in [UPSTREAM.json](UPSTREAM.json). Original bibliographic
annotations accompany the copied PaperLib modules under `annotations/`; these
retain references to the external mathematical literature used by upstream.

The supporting Tau Ceti code comes independently from
[TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti), commit
[`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0),
as pinned by PaperLib's upstream `lake-manifest.json`. Its sources, original author
headers, and Apache-2.0 [license](../TauCeti/LICENSE) remain under `../TauCeti/`.
The manifest distinguishes newly added modules from previously vendored modules
refreshed to this revision. Earlier notices remain as historical provenance.

Local adaptations:

- Import paths are relocated under `LowDimensionalTopology.External`; mathematical
  namespaces are retained so that the actual upstream definitions and proofs are used.
- Tau Ceti copies retain their upstream `autoImplicit = true` elaboration setting
  locally; project-specific bridges keep the project's `autoImplicit = false`.
- Previously selected Tau Ceti excerpts needed by this closure are expanded to the
  pinned upstream implementations. Existing consumers are checked with the project.
- Old `TauCeti.FundamentalGroup` names remain available as transparent aliases or
  theorems using their upstream implementations in the root `FundamentalGroup`
  namespace, preserving the project's earlier public interfaces.
- `TauCeti/Topology/Compactification/OnePoint/PGLTriples.lean` becomes a compatibility
  entrypoint re-exporting its original full modules, avoiding duplicate declarations.
- `TwistGenerationProof/HandleSurfaceBridge.lean` retains the four declarations
  constructing the polygon and hyperbolic-model homeomorphisms. Later Euler/genus
  and orientation corollaries and their unused imports are omitted; the retained
  proofs are unchanged. The exact selection is listed in `UPSTREAM.json`.
- The older Tau Ceti `Singular/Subdivision/Small/Homotopy.lean` consumer retains
  its original small-chain helper using the refreshed chains API; this restores
  compatibility without changing the shared high-level subdivision statements.
- Original upstream import visibility is retained; older project consumers add
  explicit imports where a previously transitive declaration is now private.
- Project-specific bridges live outside this directory and are reviewed against
  the existing closed-surface, marking, and curve definitions.

These copies use Lean and Mathlib v4.36.0. The upstream Fenchel–Nielsen
`megatheorem` is outside this selection.
