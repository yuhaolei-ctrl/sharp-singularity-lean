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

/-!
# Sharp singularity probabilities for random cubic and quartic graphs: the reduction

This is the statement surface (Challenge) of a Lean formalization accompanying the
paper *Sharp singularity probabilities for random cubic and quartic graphs* by
Yuhao Lei. Let `A_{n,d}` be the adjacency matrix of a uniformly random simple
`d`-regular graph on `n` labelled vertices. Theorem 1.1 of the paper asserts that
for `d ∈ {3, 4}`

  `P(det A_{n,d} = 0) = (d!/2 · ((d-1)/d)^d + o(1)) · n^(2-d)`  (`n d` even),

i.e. `n^(d-2) · P(det A_{n,d} = 0) → c_d` with `c_3 = 8/9`, `c_4 = 243/64`; this is
the proposition `SharpSingularity.SingularityAsymptotic d` below.

**What is and is not proved here.** The paper's proof combines an elementary
reduction (its Section 1) with deep analytic estimates (the twin count via Janson's
simplicity formula, local kernel bounds for random pairings, and Fourier estimates
using the Eisner–Tao inverse theorem). This formalization proves the reduction
completely, with no `sorry` and only the standard axioms, and records the analytic
estimates as explicit hypotheses:

* `TwinAsymptotic d` — Lemma 1.2: `n^(d-2) · P(∃ twin pair) → c_d`;
* `StoppingSetBound d δ` — Lemma 3.1: `n^(d-2) · P(∃ stopping set, 3 ≤ |S| ≤ δn) → 0`;
* `WitnessBounds d δ` — estimate (5), and Proposition 1.4 combined with Markov's
  inequality and Janson's simplicity formula (1), transferred to the uniform simple
  model: the bad kernel event is `o(n^(2-d))` and
  `P(L_q(A) ≥ φ(q)) ≤ K B^(-2) n^(2-d)` for moduli `q = p r` chosen depending on `B`.

The headline theorem `singularityAsymptotic_of_inputs` states that these inputs
imply Theorem 1.1 (for every `d ≥ 1`). **Lemma 1.2 is now proved** (`twinAsymptotic`,
for every `d ≥ 3`), via a formalization of the configuration (pairing) model and of
Janson's simplicity formula (1), whose graph-counting form is
`tendsto_card_regularGraphs`. **Lemma 3.1 is now proved** (`stoppingSetBound`, for
every `d ≥ 3` and all small `δ`) by a first-moment union bound over dense vertex sets in
the pairing model. Hence `singularityAsymptotic_of_witness` derives Theorem 1.1 from the
witness bounds alone; that remaining analytic input (estimate (5), Proposition 1.4, and
the Fourier estimates behind them) is **not yet** formalized. The supporting deterministic theorems are
`isSingular_of_hasTwins` (twins give the lower bound mechanism),
`lifting_congruences` (Lemma 1.3), and `totient_le_liftedWitnessCount`, the
deterministic heart of the proof of Theorem 1.1: a singular twin-free graph with no
small stopping set and no bad kernel vector has `L_q(A) ≥ φ(q)`.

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


/-! ## Compared theorems -/

/-- **Theorem 1.1, conditional on the analytic inputs.** For every degree `d ≥ 1`, the
twin asymptotic (Lemma 1.2), the stopping-set bound (Lemma 3.1) and the witness bounds
(estimate (5) and Proposition 1.4) imply
`n^(d-2) · P(det A_{n,d} = 0) → d!/2 · ((d-1)/d)^d` along `n d` even. -/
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

/-- **The deterministic core of the proof of Theorem 1.1.** For a singular, twin-free
simple `d`-regular graph (`d ≥ 1`) with no stopping set of size in `[3, t]`, `d t < n`,
and primes `p, r > d` such that the bad kernel event of (5) fails, the lifted witness
count satisfies `L_{pr}(A) ≥ φ(pr)`. -/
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

/-- **Theorem 1.1, conditional on Lemma 3.1 and the witness bounds only.** -/
theorem singularityAsymptotic_of_stopping_witness (d : ℕ) (hd : 3 ≤ d)
    (h : ∃ δ : ℝ, 0 < δ ∧ δ * d < 1 ∧ StoppingSetBound d δ ∧ WitnessBounds d δ) :
    SingularityAsymptotic d := by
  sorry

/-- **Lemma 3.1 (no small stopping sets).** For every `d ≥ 3` there is `δ₀ > 0` such that
`n^(d-2) · P(G_{n,d} has a stopping set S with 3 ≤ |S| ≤ δ n) → 0` for all `0 < δ ≤ δ₀`. -/
theorem stoppingSetBound (d : ℕ) (hd : 3 ≤ d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → StoppingSetBound d δ := by
  sorry

/-- **Theorem 1.1, conditional on the witness bounds only** (for all small `δ`). -/
theorem singularityAsymptotic_of_witness (d : ℕ) (hd : 3 ≤ d)
    (h : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → WitnessBounds d δ) :
    SingularityAsymptotic d := by
  sorry

/-- `c_3 = 8/9`. -/
theorem twinConst_three : twinConst 3 = 8 / 9 := by
  sorry

/-- `c_4 = 243/64`. -/
theorem twinConst_four : twinConst 4 = 243 / 64 := by
  sorry

end SharpSingularity
