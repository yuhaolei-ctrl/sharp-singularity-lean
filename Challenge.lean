module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp singularity probabilities for random cubic graphs

This is the statement surface (Challenge) of a Lean formalization accompanying the
paper *Sharp singularity probabilities for random cubic and quartic graphs* by
Yuhao Lei. Let `A_{n,d}` be the adjacency matrix of a uniformly random simple
`d`-regular graph on `n` labelled vertices. Theorem 1.1 of the paper asserts that
for `d ∈ {3, 4}`

  `P(det A_{n,d} = 0) = (d!/2 · ((d-1)/d)^d + o(1)) · n^(2-d)`  (`n d` even),

i.e. `n^(d-2) · P(det A_{n,d} = 0) → c_d` with `c_3 = 8/9`, `c_4 = 243/64`; this is
the proposition `SharpSingularity.SingularityAsymptotic d` below.

**Main result: Theorem 1.1 in degree three, unconditionally.** The headline theorems are
`singularityAsymptotic_three : SingularityAsymptotic 3` and its explicit form
`singular_prob_cubic`: for a uniformly random simple cubic graph on `n` labelled vertices
(`n` even), `n · P(det A_{n,3} = 0) → 8/9`. They are proved with no `sorry` and only the
standard axioms `propext`, `Classical.choice`, `Quot.sound`. The degree-four case of
Theorem 1.1 is **not** proved here (see below).

The proof follows the paper. Its ingredients, all formalized in the library and several
compared below, are:

* the reduction of Section 1: `singularityAsymptotic_of_inputs` derives Theorem 1.1, for
  every `d ≥ 1`, from three inputs `TwinAsymptotic d`, `StoppingSetBound d δ` and
  `WitnessBounds d δ`; the deterministic heart is `totient_le_liftedWitnessCount` (a
  singular twin-free graph with no small stopping set and no bad kernel vector has
  `L_q(A) ≥ φ(q)` lifted witnesses), with `isSingular_of_hasTwins` and
  `lifting_congruences` (Lemma 1.3);
* Lemma 1.2 (`twinAsymptotic`, every `d ≥ 3`) via the configuration (pairing) model and
  Janson's simplicity formula (1), whose counting form is `tendsto_card_regularGraphs`;
* Lemma 3.1, stopping sets (`stoppingSetBound`, every `d ≥ 3`);
* the orthogonality identity (3) and the reduction of the witness bounds to the
  pairing-model Fourier estimates of Proposition 1.4 (`singularityAsymptotic_of_fourier`);
* Lemma 2.1, the uniform coset gap (`coset_gap`, proved without the Eisner–Tao inverse
  theorem), and the local kernel bound (9) in degree three (`kernel_bound_three`);
* in the library only (not compared): the local transfer estimate (10), the singleton-orbit
  estimate (Lemma 4.1), the occupancy Fourier bound (13), the near-dual analysis of
  Section 4, the large-alphabet type bound of Section 5, and estimates (5)–(7) in degree
  three, which give Proposition 1.4 for `d = 3` with the paper's order of constants
  (`δ` chosen after `B`).

Conventions: graphs are `SimpleGraph (Fin n)`; probabilities are counting ratios
over the finite set of labelled simple `d`-regular graphs; `n^(d-2)` uses natural
subtraction, which is the intended exponent for `d ≥ 2`.
-/

@[expose] public section

namespace SharpSingularity

open Filter Topology Matrix

/-- The finite set of all simple `d`-regular graphs on the vertex set `Fin n = {0, …, n-1}`
(labelled graphs, every vertex of degree exactly `d`). -/
noncomputable def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G => G.IsRegularOfDegree d

/-- `regProb n d P` is the probability that a uniformly random simple `d`-regular graph
on `Fin n` has property `P`, i.e. `#{G regular : P G} / #{G regular}`. It is `0` when no
such graph exists (that is, when `n d` is odd or `d ≥ n`). -/
noncomputable def regProb (n d : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ := by
  classical
  exact ((regularGraphs n d).filter P).card / (regularGraphs n d).card

/-- `G` is singular if the determinant of its `0/1` integer adjacency matrix `A` vanishes. -/
noncomputable def IsSingular {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact (G.adjMatrix ℤ).det = 0

/-- The constant `c_d = (d!/2) ((d-1)/d)^d` of the paper (`c_3 = 8/9`, `c_4 = 243/64`). -/
noncomputable def twinConst (d : ℕ) : ℝ :=
  (d.factorial : ℝ) / 2 * (((d : ℝ) - 1) / d) ^ d

/-- The filter `n → ∞` restricted to those `n` with `n d` even (the only `n` for which
`d`-regular graphs on `n` vertices exist). -/
def evenAtTop (d : ℕ) : Filter ℕ := atTop ⊓ 𝓟 {n | Even (n * d)}

/-- The statement of Theorem 1.1 for degree `d`:
`P(det A_{n,d} = 0) = (c_d + o(1)) n^(2-d)`, written equivalently as
`n^(d-2) · P(det A_{n,d} = 0) → c_d` as `n → ∞` with `n d` even. -/
def SingularityAsymptotic (d : ℕ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) * regProb n d IsSingular) (evenAtTop d)
    (𝓝 (twinConst d))

/-- `G` has a twin pair: two distinct vertices with the same open neighbourhood. -/
def HasTwins {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v, u ≠ v ∧ G.neighborSet u = G.neighborSet v

/-- `S` is a stopping set of `G`: no vertex (row of `A`) has exactly one neighbour in `S`. -/
def IsStopping {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i, Set.ncard {j | j ∈ S ∧ G.Adj i j} ≠ 1

/-- `G` has a stopping set `S` with `3 ≤ |S| ≤ t`. -/
def HasSmallStopping {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  ∃ S : Finset (Fin n), 3 ≤ S.card ∧ S.card ≤ t ∧ IsStopping G S

/-- The word `x ∈ (ℤ/mℤ)^n` is within Hamming distance `t` of a constant word
(membership in `N_m` of the paper when `t = ⌊δ n⌋`). -/
def NearConst {n m : ℕ} (t : ℕ) (x : Fin n → ZMod m) : Prop :=
  ∃ c : ZMod m, Set.ncard {i | x i ≠ c} ≤ t

/-- Some residue occurs more than `cap` times in the word `x` (the event `E_p` of the paper). -/
def CapExceeded {n m : ℕ} (cap : ℕ) (x : Fin n → ZMod m) : Prop :=
  ∃ a : ZMod m, cap < Set.ncard {i | x i = a}

/-- The bad kernel event of estimate (5): some null vector `x` of `A` modulo `p` lies at
Hamming distance more than `t` from every constant word and exceeds the occupancy cap. -/
noncomputable def BadKernel {n : ℕ} (G : SimpleGraph (Fin n)) (p t cap : ℕ) : Prop := by
  classical
  exact ∃ x : Fin n → ZMod p, G.adjMatrix (ZMod p) *ᵥ x = 0 ∧ ¬ NearConst t x ∧ CapExceeded cap x

/-- `x ∈ (ℤ/qℤ)^n`, `q = p r`, is a lifted witness (a summand of `L_q(A)` in (2)): its
reduction mod `p` is far from constants and respects the cap, its reduction mod `r` is far
from constants, `A x ≡ 0 (mod q)`, and `xᵀ A x ≡ 0 (mod q²)` for the canonical
representatives `0 ≤ xᵢ < q`. -/
noncomputable def IsLiftedWitness {n : ℕ} (G : SimpleGraph (Fin n)) (p r t cap : ℕ)
    (x : Fin n → ZMod (p * r)) : Prop := by
  classical
  exact (¬ NearConst t (fun i => (x i).cast : Fin n → ZMod p) ∧
      ¬ CapExceeded cap (fun i => (x i).cast : Fin n → ZMod p)) ∧
    ¬ NearConst t (fun i => (x i).cast : Fin n → ZMod r) ∧
    G.adjMatrix (ZMod (p * r)) *ᵥ x = 0 ∧
    ((p * r : ℕ) ^ 2 : ℤ) ∣ ∑ i, ∑ j, G.adjMatrix ℤ i j * ((x i).val : ℤ) * ((x j).val : ℤ)

/-- The lifted witness count `L_q(A)` of (2), `q = p r`. -/
noncomputable def liftedWitnessCount {n : ℕ} (G : SimpleGraph (Fin n)) (p r t cap : ℕ) : ℕ :=
  Nat.card {x : Fin n → ZMod (p * r) // IsLiftedWitness G p r t cap x}

/-- **Input A (Lemma 1.2, the twin count).** `n^(d-2) · P(∃ twin pair) → c_d`. -/
def TwinAsymptotic (d : ℕ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) * regProb n d HasTwins) (evenAtTop d)
    (𝓝 (twinConst d))

/-- **Input B (Lemma 3.1).** `n^(d-2) · P(∃ stopping set S, 3 ≤ |S| ≤ δ n) → 0`. -/
def StoppingSetBound (d : ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) * regProb n d (fun G => HasSmallStopping G ⌊δ * n⌋₊))
    (evenAtTop d) (𝓝 0)

/-- **Input C (estimate (5) and Proposition 1.4 with Markov's inequality).** There is a
constant `K` such that for every `B ≥ 1` there are primes `p_n ≠ r_n` exceeding `d` and caps
`m_n` with `n^(d-2) · P(bad kernel event) → 0` and, eventually,
`n^(d-2) · P(L_{p_n r_n}(A) ≥ φ(p_n r_n)) ≤ K / B²`. -/
def WitnessBounds (d : ℕ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, ∀ B : ℝ, 1 ≤ B → ∃ p r cap : ℕ → ℕ,
    (∀ᶠ n in evenAtTop d, (p n).Prime ∧ (r n).Prime ∧ p n ≠ r n ∧ d < p n ∧ d < r n) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) *
        regProb n d (fun G => BadKernel G (p n) ⌊δ * n⌋₊ (cap n))) (evenAtTop d) (𝓝 0) ∧
    ∀ᶠ n : ℕ in evenAtTop d, (n : ℝ) ^ (d - 2) * regProb n d
        (fun G => (p n * r n).totient ≤ liftedWitnessCount G (p n) (r n) ⌊δ * n⌋₊ (cap n)) ≤
      K / B ^ 2


/-! ## Proposition 1.4 in the pairing model

The configuration (pairing) model on the stubs `Fin n × Fin d`, the Fourier forms `T_k` and
`F_q(f, Y; w)` of Section 1, and the statement of Proposition 1.4 (estimates (4)–(7)). These
definitions are copied verbatim from `SharpSingularity/Pairing/Basic.lean` and
`SharpSingularity/Prop14/`. -/

section Prop14

open Finset Complex

variable {n d : ℕ}

/-- `σ` is a pairing of the stubs `Fin n × Fin d`: a fixed-point-free involution. -/
def IsPairing (σ : Equiv.Perm (Fin n × Fin d)) : Prop :=
  ∀ x, σ (σ x) = x ∧ σ x ≠ x

/-- The finite set of all pairings of the stubs `Fin n × Fin d`. -/
noncomputable def pairings (n d : ℕ) : Finset (Equiv.Perm (Fin n × Fin d)) := by
  classical
  exact univ.filter IsPairing

/-- Multigraph adjacency matrix of a pairing: the number of ordered stub pairs `(i, j)`
with `σ (u, i) = (v, j)` (so a loop contributes `2` to the diagonal). -/
noncomputable def pairAdj (σ : Equiv.Perm (Fin n × Fin d)) (u v : Fin n) : ℕ := by
  classical
  exact (univ.filter fun ij : Fin d × Fin d => σ (u, ij.1) = (v, ij.2)).card

/-- Integer (multigraph) adjacency matrix of a pairing; loops count twice. -/
noncomputable def pairMat (σ : Equiv.Perm (Fin n × Fin d)) : Matrix (Fin n) (Fin n) ℤ :=
  fun u v => (pairAdj σ u v : ℤ)

/-- The far, cap-exceeding kernel vectors modulo `p` (the summands of (5)). -/
def IsBadKernelVec (A : Matrix (Fin n) (Fin n) ℤ) (p t cap : ℕ) (x : Fin n → ZMod p) : Prop :=
  A.map (Int.cast : ℤ → ZMod p) *ᵥ x = 0 ∧ ¬ NearConst t x ∧ CapExceeded cap x

/-- The number of far, cap-exceeding kernel vectors modulo `p`. -/
noncomputable def badKernelCount (A : Matrix (Fin n) (Fin n) ℤ) (p t cap : ℕ) : ℕ :=
  Nat.card {x : Fin n → ZMod p // IsBadKernelVec A p t cap x}

/-- Expectation of `f` under the uniform pairing. -/
noncomputable def pairExp (n d : ℕ) (f : Equiv.Perm (Fin n × Fin d) → ℝ) : ℝ :=
  (∑ σ ∈ pairings n d, f σ) / (pairings n d).card

/-- `e_m(t) = exp(2πi t/m)` on `ℤ/mℤ`. -/
noncomputable abbrev eM (m : ℕ) [NeZero m] : AddChar (ZMod m) ℂ := ZMod.stdAddChar

/-- The integer quadratic form `xᵀ A x` at canonical representatives. -/
def quadForm (A : Matrix (Fin n) (Fin n) ℤ) {q : ℕ} (x : Fin n → ZMod q) : ℤ :=
  ∑ i, ∑ j, A i j * ((x i).val : ℤ) * ((x j).val : ℤ)

/-- The twisted Fourier form `T_k(A)` of (3), for a fixed matrix. -/
noncomputable def twistSum (A : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) [NeZero q]
    (g : (Fin n → ZMod q) → ℂ) (k : ZMod q) : ℂ :=
  ((q : ℂ) ^ n)⁻¹ * ∑ x, ∑ y, g x * eM q (y ⬝ᵥ (A.map (Int.cast : ℤ → ZMod q) *ᵥ x)) *
    eM (q ^ 2) (((k.val : ℤ) * quadForm A x : ℤ) : ZMod (q ^ 2))

/-- Complex expectation under the uniform pairing. -/
noncomputable def pairExpC (n d : ℕ) (f : Equiv.Perm (Fin n × Fin d) → ℂ) : ℂ :=
  (∑ σ ∈ pairings n d, f σ) / (pairings n d).card

/-- The admissibility gate `g(x) = g_p(x_p) 1_{D_r}(x_r)` of (2), `x ∈ (ℤ/prℤ)^n`. -/
def witnessGate (p r t cap : ℕ) (x : Fin n → ZMod (p * r)) : Prop :=
  (¬ NearConst t (fun i => (x i).cast : Fin n → ZMod p) ∧
      ¬ CapExceeded cap (fun i => (x i).cast : Fin n → ZMod p)) ∧
    ¬ NearConst t (fun i => (x i).cast : Fin n → ZMod r)

/-- The gate as a `0/1` function. -/
noncomputable def gateFun (p r t cap : ℕ) (x : Fin n → ZMod (p * r)) : ℂ := by
  classical
  exact if witnessGate p r t cap x then 1 else 0

/-- `T_k` of (3). -/
noncomputable def twistForm (n d q : ℕ) [NeZero q] (g : (Fin n → ZMod q) → ℂ)
    (w : Equiv.Perm (Fin n × Fin d) → ℝ) (k : ZMod q) : ℂ :=
  pairExpC n d fun σ => (w σ : ℂ) * twistSum (pairMat σ) q g k

/-- `F_q(f, Y; w) = ∑_{y ∈ Y} E[w E_x f(x) e_q(yᵀAx)]`. -/
noncomputable def fourierForm (n d q : ℕ) [NeZero q] (f : (Fin n → ZMod q) → ℂ)
    (Y : (Fin n → ZMod q) → Prop) (w : Equiv.Perm (Fin n × Fin d) → ℝ) : ℂ := by
  classical
  exact pairExpC n d fun σ => (w σ : ℂ) * (((q : ℂ) ^ n)⁻¹ *
    ∑ y ∈ univ.filter Y, ∑ x, f x * eM q (y ⬝ᵥ ((pairMat σ).map (Int.cast : ℤ → ZMod q) *ᵥ x)))

/-- **Proposition 1.4** (with the parameter choices of Section 1), as expectations over a
uniform pairing `σ` of the stubs `Fin n × Fin d`: for every `B ≥ 1` there are primes `p ≠ r`
exceeding `d` with `q = pr`, `B² n^(d-2) ≤ q² ≤ n⁴`, caps, and some pairing-dependent weight
`w_n(σ) ∈ [0, 1]`, such that
(4) `E[1 - w] = o(n^{-K})`, (5) `E ∑_{x ∈ ker_p A} g⁺_p(x) = o(n^{-K})` for every `K`,
(6) `F_q(g, N_q; w) = 1 + o(1)`, and
(7) `max_{k ≠ 0} |T_k| + |T_0 - F_q(g, N_q; w)| = O(e^{-cn})`.
Any weight with values in `[0, 1]` is allowed. The paper's weight `w = P(G | σ)` (the
conditional probability of its graph-and-tag event given the pairing) is one choice; the
degree-three proof uses `w ≡ 1`. -/
def FourierEstimates (d : ℕ) (δ : ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ p r cap : ℕ → ℕ, ∃ w : ∀ n : ℕ, Equiv.Perm (Fin n × Fin d) → ℝ,
    (∀ᶠ n in evenAtTop d, (p n).Prime ∧ (r n).Prime ∧ p n ≠ r n ∧ d < p n ∧ d < r n ∧
        B ^ 2 * (n : ℝ) ^ (d - 2) ≤ ((p n * r n : ℕ) : ℝ) ^ 2 ∧
        ((p n * r n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2) ∧
    (∀ n σ, 0 ≤ w n σ ∧ w n σ ≤ 1) ∧
    (∀ K : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ K * pairExp n d (fun σ => 1 - w n σ))
      (evenAtTop d) (𝓝 0)) ∧
    (∀ K : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ K *
        pairExp n d (fun σ => (badKernelCount (pairMat σ) (p n) ⌊δ * n⌋₊ (cap n) : ℝ)))
      (evenAtTop d) (𝓝 0)) ∧
    (∀ ε > 0, ∀ᶠ n in evenAtTop d, ∀ [NeZero (p n * r n)],
      ‖fourierForm n d (p n * r n) (gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n))
          (NearConst ⌊δ * n⌋₊) (w n) - 1‖ ≤ ε) ∧
    (∃ c > 0, ∃ C : ℝ, ∀ᶠ n in evenAtTop d, ∀ [NeZero (p n * r n)],
      (∀ k : ZMod (p n * r n), k ≠ 0 →
        ‖twistForm n d (p n * r n) (gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n)) (w n) k‖ ≤
          C * Real.exp (-(c * n))) ∧
      ‖twistForm n d (p n * r n) (gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n)) (w n) 0 -
          fourierForm n d (p n * r n) (gateFun (p n) (r n) ⌊δ * n⌋₊ (cap n))
            (NearConst ⌊δ * n⌋₊) (w n)‖ ≤ C * Real.exp (-(c * n)))

end Prop14


section Section2

open Finset Complex

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- A symmetric nondegenerate bicharacter of modulus one. -/
structure IsBichar (W : Γ → Γ → ℂ) : Prop where
  norm_eq : ∀ a b, ‖W a b‖ = 1
  symm : ∀ a b, W a b = W b a
  add_left : ∀ a a' b, W (a + a') b = W a b * W a' b
  nondeg : ∀ a, (∀ b, W a b = 1) → a = 0

/-- `H` is self-dual for `W`: `H = H^⊥`. -/
def IsSelfDual (W : Γ → Γ → ℂ) (H : AddSubgroup Γ) : Prop :=
  ∀ a, a ∈ H ↔ ∀ h ∈ H, W a h = 1

open Classical in
/-- `π` is `δ`-far: every coset of every self-dual subgroup has mass at most `1 - δ`. -/
def IsFar (W : Γ → Γ → ℂ) (π : Γ → ℝ) (δ : ℝ) : Prop :=
  ∀ H : AddSubgroup Γ, IsSelfDual W H → ∀ a0 : Γ,
    ∑ x ∈ univ.filter (fun x => x - a0 ∈ H), π x ≤ 1 - δ

/-- The number of solutions of `A x ≡ 0 (mod ℓ)`. -/
noncomputable def kerCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (ℓ : ℕ) : ℕ :=
  Nat.card {x : Fin n → ZMod ℓ // A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ x = 0}

end Section2

/-! ## Compared theorems -/

/-- **Theorem 1.1, conditional on the analytic inputs.** For every degree `d ≥ 1`, the
twin asymptotic (Lemma 1.2), together with the stopping-set bound (Lemma 3.1) and the
witness bounds (estimate (5) and Proposition 1.4) at one common cutoff `δ` with
`0 < δ < 1/d` (`δ d < 1`), implies
`n^(d-2) · P(det A_{n,d} = 0) → d!/2 · ((d-1)/d)^d` along `n d` even. All three hypotheses
are probabilities for the uniform random simple `d`-regular graph. -/
theorem singularityAsymptotic_of_inputs (d : ℕ) (hd : 1 ≤ d) (htwin : TwinAsymptotic d)
    (h : ∃ δ : ℝ, 0 < δ ∧ δ * d < 1 ∧ StoppingSetBound d δ ∧ WitnessBounds d δ) :
    SingularityAsymptotic d := by
  sorry

/-- A twin pair `u ≠ v`, `N(u) = N(v)`, makes the adjacency matrix singular (rows `u` and
`v` coincide; equivalently `e_u - e_v` is a null vector). -/
theorem isSingular_of_hasTwins {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasTwins G) :
    IsSingular G := by
  sorry

/-- **Lemma 1.3 (lifting).** If `A` is an integer symmetric matrix, `A w = 0`, and
`x ≡ h w (mod q)` coordinatewise, then `A x ≡ 0 (mod q)` and `xᵀ A x ≡ 0 (mod q²)`. -/
theorem lifting_congruences {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.IsSymm)
    (w x : Fin n → ℤ) (hw : A *ᵥ w = 0) (q h : ℤ) (hx : ∀ i, q ∣ x i - h * w i) :
    (∀ i, q ∣ (A *ᵥ x) i) ∧ q ^ 2 ∣ ∑ i, ∑ j, A i j * x i * x j := by
  sorry

/-- **The deterministic core of the proof of Theorem 1.1.** Let `G` be a singular simple
`d`-regular graph (`d ≥ 1`) that is twin-free and has no stopping set `S` with
`3 ≤ |S| ≤ t`, where `d t < n`, let `p, r > d` be primes, and suppose the bad kernel event
of (5) fails (no null vector mod `p` is both far from constants and cap-exceeding). Then
the number of lifted witnesses (`IsLiftedWitness`: reduction mod `p` far from constants
and within the occupancy cap, reduction mod `r` far from constants, `A x ≡ 0 (mod pr)`,
`xᵀ A x ≡ 0 (mod (pr)²)`) satisfies `L_{pr}(A) ≥ φ(pr)`. -/
theorem totient_le_liftedWitnessCount {n d p r t cap : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) (hd : 1 ≤ d) (hp : p.Prime) (hr : r.Prime)
    (hdp : d < p) (hdr : d < r) (hdt : d * t < n)
    (hsing : IsSingular G) (htw : ¬ HasTwins G) (hst : ¬ HasSmallStopping G t)
    (hbad : ¬ BadKernel G p t cap) :
    (p * r).totient ≤ liftedWitnessCount G p r t cap := by
  sorry

/-- **Janson's formula, counting form** (Bender–Canfield, Bollobás). For fixed `d ≥ 1`,
`#{simple d-regular graphs on [n]} · (d!)^n / (nd - 1)!! → exp (-(d² - 1)/4)` as `n → ∞`
with `n d` even. -/
theorem tendsto_card_regularGraphs (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => ((regularGraphs n d).card * d.factorial ^ n : ℝ) /
      (n * d - 1).doubleFactorial) (evenAtTop d)
      (𝓝 (Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)))) := by
  sorry

/-- **Lemma 1.2 (the twin count).** For every `d ≥ 3`,
`n^(d-2) · P(G_{n,d} has a twin pair) → c_d = d!/2 · ((d-1)/d)^d`. -/
theorem twinAsymptotic (d : ℕ) (hd : 3 ≤ d) : TwinAsymptotic d := by
  sorry

/-- **Theorem 1.1, conditional on Lemma 3.1 and the witness bounds only**, both at one
common cutoff `δ` with `0 < δ < 1/d` (`δ d < 1`), as probabilities for the uniform random
simple `d`-regular graph. Lemma 1.2 is proved. -/
theorem singularityAsymptotic_of_stopping_witness (d : ℕ) (hd : 3 ≤ d)
    (h : ∃ δ : ℝ, 0 < δ ∧ δ * d < 1 ∧ StoppingSetBound d δ ∧ WitnessBounds d δ) :
    SingularityAsymptotic d := by
  sorry

/-- **Lemma 3.1 (no small stopping sets).** For every `d ≥ 3` there is `δ₀ > 0` such that
`n^(d-2) · P(G_{n,d} has a stopping set S with 3 ≤ |S| ≤ δ n) → 0` for all `0 < δ ≤ δ₀`. -/
theorem stoppingSetBound (d : ℕ) (hd : 3 ≤ d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → StoppingSetBound d δ := by
  sorry

/-- **Theorem 1.1, conditional on the witness bounds only**, required for all sufficiently
small `δ > 0` (probabilities for the uniform random simple `d`-regular graph). -/
theorem singularityAsymptotic_of_witness (d : ℕ) (hd : 3 ≤ d)
    (h : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → WitnessBounds d δ) :
    SingularityAsymptotic d := by
  sorry

/-- **Theorem 1.1, conditional on Proposition 1.4 only.** The hypothesis
`FourierEstimates d δ` consists of expectations over a uniform pairing, with some weight
`w_n(σ) ∈ [0, 1]`, and is required for all sufficiently small `δ > 0`. Lemmas 1.2 and 3.1,
the orthogonality identity (3), Markov's inequality and the transfer from pairings to simple
graphs are proved. -/
theorem singularityAsymptotic_of_fourier (d : ℕ) (hd : 3 ≤ d)
    (h : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → FourierEstimates d δ) :
    SingularityAsymptotic d := by
  sorry

/-- **Lemma 2.1 (uniform coset gap).** For a symmetric nondegenerate bicharacter `W` on a
finite abelian group of order `M` and a law `π` that is `δ`-far from every coset of every
self-dual subgroup, with `0 < δ ≤ 1`,
`|∑ W(a,b) (π_a π_b)^{1-u} ζ_a ζ_b| ≤ (1 - (δ/1000)²)^{min(2u,1-2u)} M^u`
for `0 ≤ u ≤ 1/2` and all phases `|ζ_a| = 1`, uniformly in the group. -/
theorem coset_gap {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hfar : IsFar W π δ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (ζ : Γ → ℂ) (hζ : ∀ a, ‖ζ a‖ = 1) :
    ‖∑ a, ∑ b, W a b * (((π a * π b) ^ (1 - u) : ℝ) : ℂ) * ζ a * ζ b‖ ≤
      (1 - (δ / 1000) ^ 2) ^ (min (2 * u) (1 - 2 * u)) * (Fintype.card Γ : ℝ) ^ u := by
  sorry

/-- **The local kernel bound (9) in degree three.** For a cubic pairing adjacency on `N`
vertices and `ℓ² ≤ 4N`, `E |ker_ℓ A_N| ≤ C^N` with `C = 2⁵ e² √3`. -/
theorem kernel_bound_three {ℓ : ℕ} [NeZero ℓ] {N : ℕ} (hN0 : 0 < N) (hN : Even (N * 3))
    (hℓ : ℓ ^ 2 ≤ 4 * N) :
    pairExp N 3 (fun σ => (kerCount (pairMat σ) ℓ : ℝ)) ≤
      (2 ^ 5 * Real.exp 1 ^ 2 * Real.sqrt 3) ^ N := by
  sorry

/-- **Theorem 1.1 in degree three, unconditionally.** For a uniformly random simple cubic
graph on `n` labelled vertices (`n` even), `n · P(det A_{n,3} = 0) → c_3 = 8/9`. -/
theorem singularityAsymptotic_three : SingularityAsymptotic 3 := by
  sorry

/-- **Theorem 1.1 in degree three, explicit form.** `n · P(det A_{n,3} = 0) → 8/9` along
even `n`, for the uniform random simple cubic graph on `Fin n`. -/
theorem singular_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 IsSingular) (evenAtTop 3) (𝓝 (8 / 9)) := by
  sorry

/-- `c_3 = 8/9`. -/
theorem twinConst_three : twinConst 3 = 8 / 9 := by
  sorry

/-- `c_4 = 243/64`. -/
theorem twinConst_four : twinConst 4 = 243 / 64 := by
  sorry

end SharpSingularity
