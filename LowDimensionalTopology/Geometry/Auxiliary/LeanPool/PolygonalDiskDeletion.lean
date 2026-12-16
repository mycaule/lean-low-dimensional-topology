/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan McCorvie, Jack McCarthy
-/
module

public import LeanPool.ClassificationOfSurfaces.Moise.PolygonalSchoenflies

@[expose] public section

/-!
# The polygonal disk left by a one-edge triangle deletion

The project uses this consequence of LeanPool's supported polygonal disk move.
The ambient homeomorphism and its PL certificate are unnecessary for the Euler
characteristic arguments, so the conclusion keeps only the residual disk.
-/

namespace LeanEval.Topology.ClassificationOfSurfaces.Moise

/-- Deleting a one-edge free triangle from a nontrivial polygonal disk mesh leaves a
polygonal disk. -/
theorem TriangleMesh.exists_polygonalDisk_eraseTriangle_of_oneEdgeFree
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsOneEdgeFreeTriangle T k)
    (hmore : 1 < M.triangles.card) :
    ∃ J' : PolygonalCircle,
      (M.eraseTriangle T.1).toPlaneComplex.support = J'.closedRegion := by
  obtain ⟨_, J', _, _, _, hremaining⟩ :=
    PolygonalCircle.TriangleMesh.exists_supported_polygonalDisk_move_of_oneEdgeFree
      M J hsupport T k hfree hmore Set.univ isOpen_univ (Set.subset_univ _)
  exact ⟨J', hremaining⟩

end LeanEval.Topology.ClassificationOfSurfaces.Moise
