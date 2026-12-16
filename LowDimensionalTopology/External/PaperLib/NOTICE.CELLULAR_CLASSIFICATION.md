# Closed orientable surface classification

The 2026-12-10 continuation imports 21 additional modules from
[Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers),
fixed revision
[`4573418837ba257bb7b870b5536c64527b803642`](https://github.com/google-deepmind/formal-papers/tree/4573418837ba257bb7b870b5536c64527b803642).
The original work belongs to the PaperLib contributors. Its Apache-2.0
[LICENSE](LICENSE), source comments, author notices where present, and all 21
corresponding bibliographic annotation files are retained.

The entrypoint is
[`CellularComplex.lean`](Topology/SurfaceMappingClass/CellularComplex.lean).
It constructs an actual finite polygonal cellular decomposition of a compact
connected Hausdorff topological surface, then uses an actual homological
orientation to produce a homeomorphism to the sphere, torus, or a closed
hyperbolic surface. It does not assume a genus or a pre-existing decomposition
of the input surface.

The project uses this result to supply its own native handle-genus witnesses.
The original complex atlas supplies the homological orientation; the native
carrier and atlas comparisons are proved separately outside this directory.
This topological result does not assert a smooth classification theorem.

The exact added dependency closure and annotation paths are recorded in
[UPSTREAM.CELLULAR_CLASSIFICATION.json](UPSTREAM.CELLULAR_CLASSIFICATION.json).
The manifest documents the original selection. PaperLib import paths use
`LowDimensionalTopology.External.PaperLib`. The current sources import `TauCeti.*`
directly from the package pinned in [lakefile.toml](../../../lakefile.toml).
Original mathematical namespaces, declarations and author attributions are retained.
