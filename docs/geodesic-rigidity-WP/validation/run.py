#!/usr/bin/env python3
"""Check the two theorem routes, the optional scalar result and their axiom dependencies."""

import argparse
from pathlib import Path
import subprocess
import tempfile


CHECK = """
@[expose] public section

open Lean Elab Command
open LowDimensionalTopology.Geometry.GeodesicRigidityWP
open LowDimensionalTopology.Unproved.GeodesicRigidityWP

private def dependencies (env : Environment) (root : Name) : NameHashSet := Id.run do
  let mut todo := #[root]
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx]!
    unless (`LowDimensionalTopology.Geometry.GeodesicRigidityWP).isPrefixOf owner ||
        (`LowDimensionalTopology.Unproved.GeodesicRigidityWP).isPrefixOf owner do continue
    seen := seen.insert n
    let some info := env.find? n | continue
    for dep in info.getUsedConstantsAsSet do todo := todo.push dep
  return seen

set_option maxHeartbeats 4000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let a := ``Kahler.projective_rigidity
  let b := ``weilPetersson_geodesic_rigidity
  let curvature := ``complexity_one_scalar
  let cover := ``BrockMargalitOrbifoldPullback
  let external := [``BersFiniteType, ``WolpertCurvature, cover, ``BrockMargalitFarey,
    ``WolpertBrockMargalitStrata, ``WengTorusBound]
  for (root, expected, steps) in [
      (a, [], [``Kahler.Projective.PreservesUnparameterizedGeodesics.exists_pureTrace,
        ``Kahler.MetricGeometry.ProjectivePotential.exists_smooth_potential,
        ``Kahler.MetricGeometry.homothetic_of_pureTrace_and_potential]),
      (b, external.take 5, [a, ``tensorSimilarity, ``riemannianEDist_scale, ``Similarity.completion,
        ``Link.match_edges, ``BoundaryScore.map, ``Pants.scale_genus_punctures_eq,
        ``Pants.Diagram.exists_maximal, ``complexity_one_pullback,
        ``Orbifold.FiniteSheetedMeasureCover.map_eq_degree_smul]),
      (curvature, [cover, ``WengTorusBound], [``complexity_one_pullback, ``sectional_scale,
        ``riemannAt_scale, ``sigma_scale])] do
    let route := dependencies env root
    for n in steps do
      unless route.contains n do throwError "Missing proof step {n} for {root}"
    for n in external do
      unless route.contains n == expected.contains n do
        throwError "Unexpected dependency status of {n} for {root}"
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {root}"
    logInfo m!"{root} uses {axs}. Verified {steps.length} proof steps."
"""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[3])
    root = parser.parse_args().repo_root.resolve()
    # Import the implementation data as well, so that Lean can inspect proof terms.
    files = sorted(path for folder in ("Geometry", "Unproved")
                   for path in (root / "LowDimensionalTopology" / folder / "GeodesicRigidityWP").rglob("*.lean"))
    names = [".".join(path.relative_to(root).with_suffix("").parts) for path in files]
    imports = "module\npublic import Lean\n" + "".join(
        f"public import {name}\nimport all {name}\n" for name in names)
    with tempfile.TemporaryDirectory(prefix="wp-verify-") as folder:
        path = Path(folder) / "Check.lean"
        path.write_text(imports + CHECK, encoding="utf-8")
        return subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", str(path)],
                              cwd=root).returncode


if __name__ == "__main__":
    raise SystemExit(main())
