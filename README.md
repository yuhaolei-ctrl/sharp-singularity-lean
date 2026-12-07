# Sharp singularity probability for random cubic graphs — Lean formalization

[![CI](../../actions/workflows/ci.yml/badge.svg)](../../actions/workflows/ci.yml)

This repository is a Lean 4 / Mathlib formalization that accompanies the paper
*Sharp singularity probabilities for random cubic and quartic graphs* (Yuhao Lei,
manuscript, 2026). It uses the Challenge/Solution layout of the
[Palomar](https://palomar-registry.org/) registry.

## The mathematics

Let `A_{n,d}` be the adjacency matrix of a uniformly random simple `d`-regular
graph on `n` labelled vertices. **Theorem 1.1** of the paper states that for
`d ∈ {3, 4}`

```
P(det A_{n,d} = 0) = ( d!/2 · ((d-1)/d)^d + o(1) ) · n^(2-d)      (n d even),
```

so `c_3 = 8/9` and `c_4 = 243/64`. The lower bound comes from *twins*: pairs of
vertices with identical neighbourhoods. For the upper bound, the paper takes a
primitive integer null vector of `A`. Its unit multiples, reduced modulo
`q = p r`, give at least `φ(q)` *lifted witnesses*. A lifted witness is a vector
`x ∈ (ℤ/qℤ)^n` with `A x ≡ 0 (mod q)` and `xᵀ A x ≡ 0 (mod q²)` whose reduction mod `p`
is far from constant words and does not exceed the occupancy cap (no residue occurs more
than `cap` times), and whose reduction mod `r` is far from constant words. The bound
`L_q(A) ≥ φ(q)` holds when the graph is singular and twin-free, has no stopping set `S`
with `3 ≤ |S| ≤ t`, `d t < n`, `p, r > d` are primes, and the bad kernel event of (5)
fails. The expected number of lifted witnesses is then shown to be about `1/q` by
Fourier analysis.

## What is formalized

**Theorem 1.1 in degree three is proved unconditionally.**

```lean
theorem singular_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 IsSingular) (evenAtTop 3) (𝓝 (8 / 9))
theorem singularityAsymptotic_three : SingularityAsymptotic 3
```

`regProb n 3 IsSingular` is the probability that the adjacency matrix of a uniformly random
simple cubic graph on `Fin n` is singular. Both theorems are checked by `lake comparator`
against `Challenge.lean` with only the axioms `propext`, `Quot.sound`, `Classical.choice`.
The degree-four case `SingularityAsymptotic 4` is **not** proved: it is derived only
conditionally, from the pairing-model Fourier estimates (`FourierEstimates 4 δ`).

| Lean declaration (in `Challenge.lean`) | Paper | Status |
|---|---|---|
| `singular_prob_cubic`, `singularityAsymptotic_three` | Theorem 1.1, `d = 3` | **proved, unconditional** |
| `singularityAsymptotic_of_inputs` | Theorem 1.1 given Lemma 1.2, Lemma 3.1, (5), Prop. 1.4 | proved, conditional on the three hypotheses below (Lemma 3.1 and the witness bounds at one common `δ` with `0 < δ < 1/d`), for every `d ≥ 1` |
| `isSingular_of_hasTwins` | twin pair ⇒ null vector `e_u − e_v` | proved |
| `lifting_congruences` | Lemma 1.3 (lifting) | proved |
| `totient_le_liftedWitnessCount` | the deterministic step `L_q(A) ≥ φ(q)` in the proof of Thm 1.1 (singular, twin-free, no stopping set with `3 ≤ \|S\| ≤ t`, `d t < n`, primes `p, r > d`, no bad kernel event) | proved |
| `twinConst_three`, `twinConst_four` | `c_3 = 8/9`, `c_4 = 243/64` | proved |
| `tendsto_card_regularGraphs` | Janson's formula (1), counting form: `#reg(n,d) · (d!)^n / (nd−1)!! → e^{−(d²−1)/4}` | proved, every `d ≥ 1`; used to transfer pairing estimates to simple graphs |
| `twinAsymptotic` | Lemma 1.2: `n^(d-2) · P(∃ twin pair) → c_d` | proved, every `d ≥ 3` |
| `singularityAsymptotic_of_stopping_witness` | Theorem 1.1 given Lemma 3.1, (5), Prop. 1.4 | proved, conditional (both at one common `δ` with `0 < δ < 1/d`), for every `d ≥ 3` |
| `stoppingSetBound` | Lemma 3.1: `n^(d-2) · P(∃ stopping set, 3 ≤ \|S\| ≤ δn) → 0` for all small `δ` | proved, every `d ≥ 3` |
| `singularityAsymptotic_of_witness` | Theorem 1.1 given (5), Prop. 1.4 (for all small `δ`) | proved, conditional on `WitnessBounds` only, for every `d ≥ 3` |
| `singularityAsymptotic_of_fourier` | Theorem 1.1 given Prop. 1.4, estimates (4)–(7), as uniform-pairing expectations | proved, conditional on `FourierEstimates d δ` for all small `δ > 0` (any weight in `[0, 1]`), for every `d ≥ 3` |
| `coset_gap` | Lemma 2.1 (uniform coset gap), for `0 < δ ≤ 1` | proved, without Eisner–Tao |
| `kernel_bound_three` | local kernel bound (9), `d = 3` | proved |

In degree three, Proposition 1.4 is proved in the library in the paper's order of constants
(`δ` is chosen after `B`): `fourierEstimatesB_three : ∀ δ₀ > 0, FourierEstimatesB 3 δ₀`
(`SharpSingularity/Main3.lean`), and `singularityAsymptotic_of_fourierB`
(`SharpSingularity/ReductionB.lean`) turns this into Theorem 1.1.

The hypotheses of the conditional theorems live in two different models:

* `StoppingSetBound d δ` (Lemma 3.1), a probability for the uniform random simple
  `d`-regular graph: `n^(d-2) · P(∃ stopping set S, 3 ≤ |S| ≤ δn) → 0`.
  **Proved** for all small `δ` (`stoppingSetBound`).
* `WitnessBounds d δ`, also probabilities for the uniform random simple `d`-regular graph:
  estimate (5), plus Proposition 1.4 combined with Markov's inequality and the transfer from
  pairings to simple graphs. It says there is a `K` such that for every `B ≥ 1` there are
  primes `p_n ≠ r_n > d` and caps for which:
  * the bad kernel event is `o(n^(2-d))`;
  * `n^(d-2) · P(L_{p_n r_n}(A) ≥ φ(p_n r_n)) ≤ K/B²` eventually.

  `singularityAsymptotic_of_inputs` and `singularityAsymptotic_of_stopping_witness` need
  `StoppingSetBound d δ` and `WitnessBounds d δ` at one common cutoff `δ` with `0 < δ < 1/d`.
* `FourierEstimates d δ` (Proposition 1.4; **proved in degree three** in its `δ`-after-`B`
  form `FourierEstimatesB 3`, open in degree four) consists of expectations over a uniform
  pairing of the stubs `Fin n × Fin d`, not simple-graph probabilities. For every `B ≥ 1`
  there are primes `p ≠ r > d`, `q = pr` with `B² n^(d-2) ≤ q² ≤ n⁴`, caps, and a
  pairing-dependent weight `w_n(σ) ∈ [0, 1]` such that
  (4) `E[1 − w] = o(n^{-K})`, (5) `E #{far cap-exceeding x ∈ ker_p A} = o(n^{-K})`,
  (6) `F_q(g, N_q; w) → 1` and (7) `max_{k≠0} |T_k| + |T_0 − F_q(g, N_q; w)| = O(e^{−cn})`.
  Any weight with values in `[0, 1]` that satisfies these estimates is allowed. The paper's
  weight `w = P(G | σ)` (the conditional probability of its graph-and-tag event) is one
  choice; the degree-three proof uses `w ≡ 1`. `singularityAsymptotic_of_fourier` needs
  `FourierEstimates d δ` for all sufficiently small `δ > 0`.

The hypotheses `TwinAsymptotic d` and `StoppingSetBound d δ` of
`singularityAsymptotic_of_inputs` are discharged by `twinAsymptotic` and
`stoppingSetBound`, and `WitnessBounds` is derived from `FourierEstimates` by the
orthogonality identity (3), Markov's inequality, `φ(q) ≥ q/4` and the transfer from
uniform pairings to uniform simple graphs, which uses Janson's formula (proved in the
library). In degree three all of Proposition 1.4 is proved (with `δ` depending on `B`,
via the `…B` variants of these statements). Degree four still needs the local kernel bound (9)
for `d = 4`, Section 6 and the appendix.

The uniform coset gap (Lemma 2.1) is proved (`coset_gap`) by an elementary argument, without
the Eisner–Tao inverse theorem.

### Divergences from the paper

* Only the degree-three case of Theorem 1.1 is proved unconditionally; degree four remains
  conditional on Proposition 1.4 (`FourierEstimates 4 δ`).
* In degree three the paper fixes `δ` after `B`; the unconditional proof uses the variants
  `WitnessBoundsB`/`FourierEstimatesB`, in which `δ` may depend on `B`. The proof uses `w ≡ 1`
  (no graph mask), the Bertrand moduli `p ∈ (n^0.49, 2n^0.49+2]`, `r ≈ B√n/p` and the cap
  `⌊n^0.99⌋`; Lemma 4.1 is proved in its mode-zero form, nonzero modes being handled by (13).
* Lemmas 1.2 and 3.1 are proved for every `d ≥ 3`, not only `d ∈ {3, 4}`.
* `StoppingSetBound` and `WitnessBounds` are phrased as simple-graph probabilities, while
  `FourierEstimates` is phrased as uniform-pairing expectations with an arbitrary weight in
  `[0, 1]`, not specifically the paper's `P(G | σ)` (which uses auxiliary tags in degree
  four). The transfer from pairings to simple graphs via Janson's formula is proved.
* `WitnessBounds` records only primality, `p ≠ r` and `p, r > d`. It drops the
  paper's size constraints on `p`, `r` and the occupancy caps.
* The conditional theorem holds for every `d ≥ 1`, not only for `d ∈ {3, 4}`.
* In the paper, Lemma 1.3 assumes a primitive null vector. Here it is stated for
  any integer vector congruent to `h w (mod q)`; primitivity is used separately
  to show that the unit multiples are distinct.
* `n^(d-2)` uses natural-number subtraction, which gives the intended exponent
  for `d ≥ 2`.

## Proof architecture

* `SharpSingularity/Defs.lean` holds the definitions, copied verbatim in
  `Challenge.lean`: regular graphs, `regProb`, `IsSingular`, twins, stopping sets,
  near-constant words, the bad kernel event, lifted witnesses, and `L_q(A)`.
* `SharpSingularity/Algebra.lean`:
  * twins ⇒ singular;
  * Lemma 1.3;
  * existence of a primitive integer null vector;
  * distinctness of unit multiples modulo `q`;
  * the support of a modular null vector is a stopping set;
  * singletons are never stopping, and a stopping pair is a twin pair.
* `SharpSingularity/Witness.lean` contains the untouched-row argument. A nonzero
  null vector modulo a prime `p > d` that is near a constant `c` must have
  `c = 0`, so its support would be a small stopping set, which is a contradiction.
  It concludes with `L_q(A) ≥ φ(q)`.
* `SharpSingularity/Main.lean` combines these:
  * `P(singular) = P(twins) + P(singular, twin-free)`;
  * a union bound on the twin-free part;
  * `B → ∞`.
* `SharpSingularity/Pairing/` builds the configuration model on the stubs
  `Fin n × Fin d`:
  * the transfer identity: each simple graph has `(d!)^n` pairings;
  * `#pairings = (nd − 1)!!`;
  * pattern probabilities, via the extension principle for partial matchings.
* `SharpSingularity/Prob/Moments.lean` gives a Poisson limit from binomial
  moments, using Bonferroni inequalities.
* `SharpSingularity/Janson/` proves Janson's formula for general stub systems
  with bounded degrees: if `L/N → λ`, then `P(no loops or multiple edges) →
  e^{−λ−λ²}`. It works by:
  * labels for loops and double edges;
  * a vertex-deficit inequality;
  * an overlap bound.

  It then specialises to `d`-regular graphs (`Regular.lean`, `GraphCount.lean`)
  and to residual stub systems (`Residual.lean`).
* `SharpSingularity/Twin/` proves Lemma 1.2:
  * twin patterns and their count;
  * the first moment with simplicity, via residual Janson applied uniformly;
  * the second binomial moment `E[C(X,2)] = O(n^{4−2d})`, where `X` is the number of
    realised twin patterns in a uniform pairing (`twin_second_moment_le`, hence
    `n^(d-2) · E[C(X,2)] → 0`, `tendsto_twinS`), via a deficit argument and grouping by
    vertex set. It controls the pairs of distinct patterns in the Bonferroni sandwich;
  * a Bonferroni sandwich.
* `SharpSingularity/Stopping/` proves Lemma 3.1:
  * a stopping set `S` forces `U = S ∪ N(S)` with `2|U| ≤ (d+2)|S|` and at least
    `|U| + max(d−1, (d−2)|U|/(d+2))` internal pairs (`Dense.lean`, `Event.lean`);
  * `P(U has ≥ k internal pairs) ≤ (d|U|)^{2k}/k! · (2/(nd))^k` (`PairCount.lean`);
  * summing over `U` gives `O(n^{−(d−1)})` for small `δ` (`Sum.lean`);
  * conditioning on simplicity via Janson's formula (`Lemma31.lean`).
* `SharpSingularity/Prop14/` reduces the witness bounds to Proposition 1.4:
  * `Reduce.lean`: Markov's inequality and the transfer to the simple model;
  * `Orthogonality.lean`: the exact identity (3);
  * `Fourier.lean`: the forms `T_k`, `F_q` and the statement `FourierEstimates`.
* `SharpSingularity/Section2/` starts the Fourier analysis of Sections 2–3:
  * `PairingSum.lean`: the Cauchy coefficient bound behind the type formula (8);
  * `ThreeLines.lean`: `Λ_u ≤ 1` for `0 ≤ u ≤ 1/2` (Hadamard three lines);
  * `Stirling.lean`: the factorial ratio of (8) and the count of words by type;
  * `KernelBound.lean`: `E|ker_ℓ A_N| ≤ e (e√d)^N 2^(N+ℓ²)`, hence the local kernel
    bound (9) in degree three (`kernel_bound_three`);
  * `Bichar.lean`: Fourier analysis for a symmetric nondegenerate bicharacter `W`;
  * `ThreeLinesInterp.lean`: `Λ_u ≤ Λ_0^{1-2u} Λ_{1/2}^{2u}`;
  * `CosetGap.lean`: **Lemma 2.1** (`coset_gap`). For a law `π` that is `δ`-far from all
    cosets of self-dual subgroups, with `0 < δ ≤ 1`,
    `|∑ W(a,b)(π_aπ_b)^{1-u} ζ_a ζ_b| ≤ (1-(δ/1000)²)^{min(2u,1-2u)} M^u` for
    `0 ≤ u ≤ 1/2` and `|ζ_a| = 1`, uniformly in the group. The proof does not use Eisner–Tao:
    * a box-norm step shows that `Λ_0 ≈ 1` forces `E|π̂(a-a')|² ≈ 1`;
    * `Λ_{1/2} ≈ 1` makes `|M^{-1/2}ψ̂|² ≈ π` nearly invariant under typical differences;
    * a spectral gap turns `{|π̂| ≥ 1/2}` into a subgroup `S`;
    * `π` then concentrates on a coset of `H = S^⊥`, and `H = H^⊥`.
* `SharpSingularity/TypeSum/` proves estimate (7) in degree three (`Twist3.lean`,
  `fourier7_three`):
  * `TwistGroup.lean` (in `Section2/`): the group `Γ_k` and its bicharacter;
  * `Words.lean`: `T_k` as a sum over label words; Lemma 2.1 per word;
  * `FarType.lean`: admitted words have `δ`-far types;
  * `OpBound.lean`, `BlockBound.lean`, `LargeWord.lean`, `LargeF0.lean`: the Section 5
    large-alphabet bound, (14) and the block-table bound (15) combined as `(14)^{2/3}(15)^{1/3}`;
  * `TypeCount.lean`, `Asymp.lean`: summation over types and the support asymptotics;
  * `Params.lean`: the Bertrand moduli `p ≈ n^{0.49}`, `r ≈ B√n/p`;
  * `Occupancy.lean`: counting forms of the occupancy bounds.
* `SharpSingularity/NearDual/` proves estimates (5) and (6) in degree three (Sections 3–4):
  * `LinAlg.lean`: kernels at different moduli, `|ker_p B_Z| |ker_r B_Z| ≤ 3^{|Z|} (pr)^v`,
    `ℓ^v ≤ |ker_ℓ B_Z|`, `3v ≤ 2|Z|` (ranks, a nonsingular minor and Hadamard's bound);
  * `LocalDefs.lean`, `LocalDecomp.lean`, `Relabel.lean`, `LocalTally.lean`, `LocalRatio.lean`,
    `LocalTransfer.lean`: the local transfer estimate (10), by comparing local stub
    configurations of the `n`-vertex and `16s`-vertex pairing models;
  * `Orbit.lean`: Lemma 4.1 (singleton-orbit estimate);
  * `CapFourier.lean`: the occupancy Fourier bound (13);
  * `CRT.lean`, `NearReduce.lean`, `Release.lean`: CRT splitting, the release of the primal
    far tests and the exact reduction of near-dual sums;
  * `Case1.lean`, `Case2.lean`, `Case2Sum.lean`, `NearExp.lean`, `Small.lean`: the short and
    long deviations and the superpolynomial bounds;
  * `Far5.lean`: the far part of (5).
* `SharpSingularity/Reduction.lean` derives Theorem 1.1 from the witness bounds, and from
  Proposition 1.4; `ReductionB.lean` does the same with `δ` chosen after `B`.
* `SharpSingularity/Main3.lean` assembles `FourierEstimatesB 3` and proves
  `singularityAsymptotic_three` and `singular_prob_cubic`.

## Repository map

* `Challenge.lean`: the statement surface. It imports only Mathlib.
* `Solution.lean`: re-exports the proofs from the `SharpSingularity` library.
* `comparator.json`: the declarations that `lake comparator` checks.
* `formalization.yaml`: provenance, scope, automation and review metadata.
* `LICENSE`: Apache License 2.0, matching `project.license`.
* `scripts/`, `test/`, `.github/workflows/ci.yml`: Palomar template checks.

## Building and checking

```text
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh      # needs Linux + bubblewrap; CI runs it
```

Local result (Lean v4.35.0, Mathlib v4.35.0): `lake comparator` reports
"Your solution is okay!" for all compared declarations, including
`singular_prob_cubic` and `singularityAsymptotic_three`. The Lean kernel, NanoDa and con-ron all accept the
solution, which uses only `propext`, `Quot.sound` and `Classical.choice`. The
development contains no `sorry`. The only `sorry`s are the deliberate
placeholders in `Challenge.lean`.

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
