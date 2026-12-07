module

public import SharpSingularity

/-!
# Proved solution

The compared declarations of `Challenge.lean` are proved in the library
`SharpSingularity` (definitions in `SharpSingularity.Defs`, deterministic algebra in
`SharpSingularity.Algebra` and `SharpSingularity.Witness`, and the probabilistic
bookkeeping in `SharpSingularity.Main`; the unconditional degree-three theorem
`singularityAsymptotic_three` and its explicit form `singular_prob_cubic` are in
`SharpSingularity.Main3`). This module re-exports them so that
Comparator can check them against the Challenge using only the standard axioms.
-/
