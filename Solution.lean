module

public import SharpSingularity

/-!
# Proved solution

The compared declarations of `Challenge.lean` are proved in the library
`SharpSingularity`: definitions in `SharpSingularity.Defs`, the deterministic algebra in
`SharpSingularity.Algebra` and `SharpSingularity.Witness`, and the two statements of
Theorem 1.1 together with the cubic forms of the twin count and the stopping-set bound in
`SharpSingularity.Cubic` (assembled from `SharpSingularity.Main3`). This module re-exports
them so that Comparator can check them against the Challenge using only the standard
axioms.
-/
