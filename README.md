# The singularity probability of a random cubic graph — Lean formalization

[![CI](../../actions/workflows/ci.yml/badge.svg)](../../actions/workflows/ci.yml)

This repository is a Lean 4 / Mathlib formalization of Theorem 1.1 of the paper
*The singularity probability of a random cubic graph* (Yuhao Lei, manuscript, 2026).
It uses the Challenge/Solution layout of the
[Palomar](https://palomar-registry.org/) registry.

## The mathematics

Let `A_n` be the adjacency matrix of a uniformly random simple cubic (3-regular) graph
`G_n` on `n` labelled vertices, `n` even, and let `X` be the number of pairs of *twins*:
distinct vertices with the same three neighbours. Twins give two equal columns, so
`det A_n = 0` whenever `X ≥ 1`. **Theorem 1.1** of the paper states that as `n → ∞`
along the even integers

```
P(det A_n = 0, X = 0) = o(1/n)     and     P(det A_n = 0) = (8/9 + o(1))/n.
```

The lower bound comes from twins (Proposition 3.1: `P(X ≥ 1) = (8/9 + o(1))/n`). For the
twin-free part, the paper takes a primitive integer null vector `w` of `A` and reduces its
unit multiples modulo `q = p r`, where `p ≈ n^0.49` and `r ≈ B n^0.01` are primes. By the
symmetry of `A` these satisfy `A x ≡ 0 (mod q)` and `xᵀ A x ≡ 0 (mod q²)` (1.1). Suppose
the graph is twin-free, has no stopping set `S` with `3 ≤ |S| ≤ δn`, and has no heavy,
far-from-constant kernel vector mod `p`. Then there are `L(A) ≥ φ(q)` such vectors in
`U = H^c × D_r` (Lemma 4.1 and Section 4). The paper then shows `E L(A) = (1 + o(1))/q` by
Fourier analysis (Proposition 4.2), and Markov's inequality gives
`n P(det A_n = 0, X = 0) ≲ e²/B²`.

## What is formalized

**Theorem 1.1 is proved in full, with no hypotheses.**

```lean
theorem singular_twinFree_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 (fun G => IsSingular G ∧ ¬ HasTwins G))
      (evenAtTop 3) (𝓝 0)
theorem singular_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 IsSingular) (evenAtTop 3) (𝓝 (8 / 9))
```

`regProb n 3 P` is the probability that a uniformly random simple cubic graph on `Fin n`
has property `P`. This is the paper's configuration-model probability conditioned on
simplicity `J`. `evenAtTop 3` is `n → ∞` along even `n`. `HasTwins G` says that two
distinct vertices have the same neighbourhood, i.e. `X ≥ 1`. `lake comparator` checks all
compared declarations against `Challenge.lean`, allowing only the axioms `propext`,
`Quot.sound` and `Classical.choice`.

| Lean declaration (in `Challenge.lean`) | Paper | Status |
|---|---|---|
| `singular_twinFree_prob_cubic` | Theorem 1.1, first statement | **proved** |
| `singular_prob_cubic` | Theorem 1.1, second statement | **proved** |
| `twin_prob_cubic` | Proposition 3.1 (`n P(X ≥ 1) → 8/9`) | proved |
| `isSingular_of_hasTwins` | twins give equal columns (Section 3) | proved |
| `lifting_congruences` | the congruences (1.1) used in Lemma 4.1 | proved |
| `totient_le_liftedWitnessCount` | the step `L(A) ≥ φ(q)` in the proof of Theorem 1.1 (Section 4) | proved, for simple `d`-regular graphs with `d ≥ 1` |
| `tendsto_card_regularGraphs` | Janson's formula behind (2.1), counting form `#reg(n,d) (d!)^n / (nd−1)!! → e^{−(d²−1)/4}` | proved, every `d ≥ 1` |
| `stoppingSet_prob_cubic` | estimate (4.5), in the weaker form `o(1/n)` | proved |
| `kernel_bound_three` | Lemma 5.1 (`E\|ker_ℓ A(N)\| ≤ C^N`) | proved, for every `ℓ ≥ 1` with `ℓ² ≤ 4N` |
| `coset_gap` | Lemma 7.1, with an explicit `η` | proved, without Eisner–Tao |

Hypotheses of the compared intermediate statements:

* `totient_le_liftedWitnessCount`:
  * `G` is a singular simple `d`-regular graph (`d ≥ 1`);
  * `G` is twin-free and has no stopping set `S` with `3 ≤ |S| ≤ t`;
  * `d t < n`;
  * `p, r > d` are primes;
  * no null vector mod `p` is both far from constants and heavy (`¬ BadKernel G p t cap`).

  A *lifted witness* (`IsLiftedWitness`) is an `x` mod `q = pr` such that:
  * its reduction mod `p` is far from constants and not heavy (no residue occurs more
    than `cap` times);
  * its reduction mod `r` is far from constants;
  * `A x ≡ 0 (mod q)` and `xᵀ A x ≡ 0 (mod q²)`.
* `kernel_bound_three`: the configuration model on `N > 0` vertices, `N` even, and any
  modulus `ℓ ≥ 1` with `ℓ² ≤ 4N`. The constant is `C = 2⁵ e² √3`.
* `coset_gap`:
  * `W` is a symmetric nondegenerate bicharacter (`W(a,b) = e(a·b)`) on a finite abelian
    group of order `M`;
  * `π` is a law that is `δ`-spread (`IsFar`), with `0 < δ ≤ 1`;
  * `0 ≤ u ≤ 1/2` and `|ζ_a| = 1`.

  The conclusion `|∑ W(a,b)(π_aπ_b)^{1-u} ζ_a ζ_b| ≤ (1-(δ/1000)²)^{min(2u,1-2u)} M^u`
  says `Λ_u(π) ≤ (1-(δ/1000)²)^{min(2u,1-2u)}`. At `u = 1/3` this is Lemma 7.1 with an
  explicit `η`.

### How the Lean proof relates to the paper

The Lean proof follows the same strategy as the paper: twins, reduction modulo `q = pr`
with the quadratic congruence, stopping sets, heavy words modulo `p`, almost constant dual
words, and cancellation over types. It was developed from an earlier, longer manuscript
version of the argument. Several intermediate steps are therefore organised differently,
and the docstrings inside `SharpSingularity/` cite that version's numbering. This table
maps the present paper to the library:

| Paper | Library |
|---|---|
| (2.1), Janson's formula | `Janson/` (general stub systems with bounded degrees), `Pairing/` |
| Lemma 2.1 (modal value zero) | `Witness.lean` (untouched-row argument) |
| Proposition 3.1 (twins) | `Twin/`: first moment with residual Janson, second binomial moment `E[C(X,2)] = O(n^{-2})` (`twin_second_moment_le`), Bonferroni |
| Lemma 4.1, proof of Theorem 1.1 | `Algebra.lean`, `Witness.lean`, `Main.lean`, `ReductionB.lean`, `Main3.lean`, `Cubic.lean` |
| (4.5), stopping sets | `Stopping/` |
| Lemma 5.1 | `Section2/KernelBound.lean` (a type-sum argument with a Cauchy estimate, not the entropy argument) |
| Lemma 5.2, Corollary 5.3 | `NearDual/LocalTransfer.lean` and its inputs (comparison with the model on `16s` vertices), `NearDual/LinAlg.lean`, `NearDual/NearExp.lean` |
| Lemma 6.1 | `NearDual/CapFourier.lean`, `NearDual/Small.lean` |
| Proposition 6.2 | `NearDual/` (short and long deviations; case 1 via permutation orbits, `Orbit.lean`; case 2, `Case2.lean`, `Case2Sum.lean`) |
| Lemma 7.1 | `Section2/CosetGap.lean` |
| Proposition 7.2 | `TypeSum/` (the `2/3`, `1/3` geometric mean of two saddle-point bounds) |
| Section 8 | `Prop14/Orthogonality.lean`, `TypeSum/Twist3.lean`, `Main3.lean` |

### Divergences from the paper

* The parameters inside the proof differ slightly:
  * `p ∈ (n^0.49, 2n^0.49 + 2]`;
  * `r` is a prime near `B√n/p`;
  * "heavy" means that some residue occurs more than `⌊n^0.99⌋` times.

  As in the paper, `δ` is chosen after `B`.
* Estimate (4.5) is compared in the weaker form `n · P(...) → 0`, which is all the proof
  uses, instead of `O(n^{-3/2})`.
* Lemma 7.1 is proved by an elementary argument instead of the Eisner–Tao theorem. The
  bound is explicit, `(1-(δ/1000)²)^{min(2u,1-2u)}`, and holds for all `0 ≤ u ≤ 1/2`.
* Lemma 5.1 is proved by a different argument. It holds for every modulus `ℓ ≥ 1` with
  `ℓ² ≤ 4N`, not only primes in `[√N, 2√N]`.
* Lemma 4.1 is split. `lifting_congruences` gives the congruences for any integer vector
  congruent to `h w (mod q)`. Primitivity is used separately, inside
  `totient_le_liftedWitnessCount`, to show that the unit multiples are distinct.
* `totient_le_liftedWitnessCount` and `tendsto_card_regularGraphs` are stated for general
  degree `d`. The library also proves the twin count and the stopping-set bound for every
  `d ≥ 3` (`twinAsymptotic`, `stoppingSetBound`); only their cubic cases are compared.

## Building and checking

```text
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh      # needs Linux + bubblewrap; CI runs it
```

Local result (Lean v4.35.0, Mathlib v4.35.0): `lake comparator` reports
"Your solution is okay!" for all compared declarations. The Lean kernel, NanoDa and
con-ron all accept the solution, which uses only `propext`, `Quot.sound` and
`Classical.choice`. The development contains no `sorry`. The only `sorry`s are the
deliberate placeholders in `Challenge.lean`.

## Repository map

* `Challenge.lean`: the statement surface. It imports only Mathlib.
* `Solution.lean`: re-exports the proofs from the `SharpSingularity` library.
* `comparator.json`: the declarations that `lake comparator` checks.
* `formalization.yaml`: provenance, scope, automation and review metadata.
* `LICENSE`: Apache License 2.0, matching `project.license`.
* `scripts/`, `test/`, `.github/workflows/ci.yml`: Palomar template checks.

## Authorship, AI use and review

The Lean code was drafted by an AI agent (Claude Code, model Claude Opus 5.5)
working from the paper, at the request of the paper's author, who is the
responsible maintainer. No human review of the Lean statements has been done
yet; see `review` in `formalization.yaml`. Novelty of the formalization has not
been assessed by a literature search. No earlier formalization of these results
is known to the authors.

## Submitting

Read the current
[Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
commit the final snapshot, and
[open the submission form](https://submit.palomar-registry.org/) with the full
40-character commit SHA and the Comparator path `comparator.json`.

## Licence

Apache License 2.0 (see `LICENSE`). Cited papers and dependencies retain their
own licences.
