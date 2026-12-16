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

The original PaperLib manifest pinned [Tau Ceti at d91980b](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0).
The historical source lists describe that migration. The current project imports
`TauCeti.*` directly from the [official package](https://github.com/TauCetiProject/TauCeti/tree/aa3cfad1274c06cff25f2b58848498b3c3f68d0f).
See [third-party notices](../../../THIRD_PARTY_NOTICES.md) for the retained collar extensions.

Local adaptations

- Only PaperLib import paths are relocated under `LowDimensionalTopology.External`.
  The mathematical namespaces are retained.
- `TwistGenerationProof/HandleSurfaceBridge.lean` retains the four declarations
  constructing the polygon and hyperbolic-model homeomorphisms. Later Euler/genus
  and orientation corollaries and their unused imports are omitted; the retained
  proofs are unchanged. The exact selection is listed in `UPSTREAM.json`.
- Original upstream import visibility is retained; older project consumers add
  explicit imports where a previously transitive declaration is now private.
- Project-specific bridges live outside this directory and are reviewed against
  the existing closed-surface, marking, and curve definitions.

The upstream Fenchel–Nielsen `megatheorem` is outside this selection.
