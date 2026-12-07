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
# The singularity probability of a random cubic graph

This is the statement surface (Challenge) of a Lean formalization of Theorem 1.1 of the
paper *The singularity probability of a random cubic graph* by Yuhao Lei. Let `A_n` be the
adjacency matrix of a uniformly random simple cubic (3-regular) graph `G_n` on `n` labelled
vertices, `n` even, and let `X` be the number of pairs of twins (distinct vertices with the
same neighbours). Theorem 1.1 states that as `n → ∞` along the even integers

  `P(det A_n = 0, X = 0) = o(1/n)`  and  `P(det A_n = 0) = (8/9 + o(1))/n`.

These are `singular_twinFree_prob_cubic` and `singular_prob_cubic` below. Both are proved
with no `sorry` and only the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

The other compared statements are ingredients of the proof:

* `twin_prob_cubic`: Proposition 3.1, `n · P(X ≥ 1) → 8/9`;
* `isSingular_of_hasTwins`: twins give equal columns (Section 3);
* `lifting_congruences`: the congruences (1.1) used in Lemma 4.1;
* `totient_le_liftedWitnessCount`: the deterministic step `L(A) ≥ φ(q)` in the proof of
  Theorem 1.1 (Section 4);
* `tendsto_card_regularGraphs`: Janson's formula behind (2.1), in counting form;
* `stoppingSet_prob_cubic`: estimate (4.5) on stopping sets, in the weaker form `o(1/n)`;
* `kernel_bound_three`: Lemma 5.1, the kernel bound in the configuration model;
* `coset_gap`: an explicit form of Lemma 7.1 (proved without the Eisner–Tao theorem).

Conventions: graphs are `SimpleGraph (Fin n)`; probabilities are counting ratios over the
finite set of labelled simple `d`-regular graphs, which is the paper's configuration-model
probability conditioned on simplicity.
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

/-- The filter `n → ∞` restricted to those `n` with `n d` even (the only `n` for which
`d`-regular graphs on `n` vertices exist). -/
def evenAtTop (d : ℕ) : Filter ℕ := atTop ⊓ 𝓟 {n | Even (n * d)}

/-- `G` has a twin pair: two distinct vertices with the same open neighbourhood. -/
def HasTwins {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v, u ≠ v ∧ G.neighborSet u = G.neighborSet v

/-- `S` is a stopping set of `G`: no vertex (row of `A`) has exactly one neighbour in `S`. -/
def IsStopping {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i, Set.ncard {j | j ∈ S ∧ G.Adj i j} ≠ 1

/-- `G` has a stopping set `S` with `3 ≤ |S| ≤ t`. -/
def HasSmallStopping {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  ∃ S : Finset (Fin n), 3 ≤ S.card ∧ S.card ≤ t ∧ IsStopping G S

/-- The word `x ∈ (ℤ/mℤ)^n` agrees with a constant word outside at most `t` coordinates
(with `t = ⌊δ n⌋` this is membership in the set `C_m` of almost constant words). -/
def NearConst {n m : ℕ} (t : ℕ) (x : Fin n → ZMod m) : Prop :=
  ∃ c : ZMod m, Set.ncard {i | x i ≠ c} ≤ t

/-- Some residue occurs more than `cap` times in the word `x` (with `cap = t - 1` this says
that `x` is heavy, `x ∈ H`, in Section 4). -/
def CapExceeded {n m : ℕ} (cap : ℕ) (x : Fin n → ZMod m) : Prop :=
  ∃ a : ZMod m, cap < Set.ncard {i | x i = a}

/-- Some null vector `x` of `A` modulo `p` is far from constants and heavy: the event
`ker_p A ∩ H ∩ D_p ≠ ∅` of (4.4). -/
noncomputable def BadKernel {n : ℕ} (G : SimpleGraph (Fin n)) (p t cap : ℕ) : Prop := by
  classical
  exact ∃ x : Fin n → ZMod p, G.adjMatrix (ZMod p) *ᵥ x = 0 ∧ ¬ NearConst t x ∧ CapExceeded cap x

/-- `x ∈ (ℤ/qℤ)^n`, `q = p r`, is a lifted witness (counted by `L(A)` in Section 4): its
reduction mod `p` is far from constants and not heavy, its reduction mod `r` is far from
constants (so `x ∈ U = H^c × D_r`), `A x ≡ 0 (mod q)`, and `xᵀ A x ≡ 0 (mod q²)` for the
representatives `0 ≤ xᵢ < q`, as in (4.2). -/
noncomputable def IsLiftedWitness {n : ℕ} (G : SimpleGraph (Fin n)) (p r t cap : ℕ)
    (x : Fin n → ZMod (p * r)) : Prop := by
  classical
  exact (¬ NearConst t (fun i => (x i).cast : Fin n → ZMod p) ∧
      ¬ CapExceeded cap (fun i => (x i).cast : Fin n → ZMod p)) ∧
    ¬ NearConst t (fun i => (x i).cast : Fin n → ZMod r) ∧
    G.adjMatrix (ZMod (p * r)) *ᵥ x = 0 ∧
    ((p * r : ℕ) ^ 2 : ℤ) ∣ ∑ i, ∑ j, G.adjMatrix ℤ i j * ((x i).val : ℤ) * ((x j).val : ℤ)

/-- The lifted witness count `L(A)` of Section 4, `q = p r`. -/
noncomputable def liftedWitnessCount {n : ℕ} (G : SimpleGraph (Fin n)) (p r t cap : ℕ) : ℕ :=
  Nat.card {x : Fin n → ZMod (p * r) // IsLiftedWitness G p r t cap x}

/-! ## The configuration model

The configuration (pairing) model on the stubs (half-edges) `Fin n × Fin d`. These
definitions are copied verbatim from `SharpSingularity/Pairing/Basic.lean` and
`SharpSingularity/Prop14/`. -/

section Pairing

open Finset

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

/-- Expectation of `f` under the uniform pairing. -/
noncomputable def pairExp (n d : ℕ) (f : Equiv.Perm (Fin n × Fin d) → ℝ) : ℝ :=
  (∑ σ ∈ pairings n d, f σ) / (pairings n d).card

end Pairing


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

/-- **Theorem 1.1, second statement.** For the uniformly random simple cubic graph on
`Fin n`, `n · P(det A_n = 0) → 8/9` as `n → ∞` along the even integers, i.e.
`P(det A_n = 0) = (8/9 + o(1))/n`. -/
theorem singular_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 IsSingular) (evenAtTop 3) (𝓝 (8 / 9)) := by
  sorry

/-- **Theorem 1.1, first statement.** For the uniformly random simple cubic graph on `Fin n`,
`n · P(det A_n = 0 and G_n has no pair of twins) → 0` along the even integers, i.e.
`P(det A_n = 0, X = 0) = o(1/n)`. -/
theorem singular_twinFree_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 (fun G => IsSingular G ∧ ¬ HasTwins G))
      (evenAtTop 3) (𝓝 0) := by
  sorry

/-- **Proposition 3.1 (twins).** `n · P(G_n has a pair of twins) → 8/9`, i.e.
`P(X ≥ 1 | J) = (8/9 + o(1))/n`; conditioning the configuration model on simplicity `J`
gives the uniform simple cubic graph. -/
theorem twin_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 HasTwins) (evenAtTop 3) (𝓝 (8 / 9)) := by
  sorry

/-- **Twins give equal columns** (Section 3). A twin pair `u ≠ v`, `N(u) = N(v)`, makes the
adjacency matrix singular (`1_u - 1_v` is a null vector). -/
theorem isSingular_of_hasTwins {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasTwins G) :
    IsSingular G := by
  sorry

/-- **The congruences (1.1), as used in Lemma 4.1.** If `A` is an integer symmetric matrix,
`A w = 0`, and `x ≡ h w (mod q)` coordinatewise, then `A x ≡ 0 (mod q)` and
`xᵀ A x ≡ 0 (mod q²)`. -/
theorem lifting_congruences {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.IsSymm)
    (w x : Fin n → ℤ) (hw : A *ᵥ w = 0) (q h : ℤ) (hx : ∀ i, q ∣ x i - h * w i) :
    (∀ i, q ∣ (A *ᵥ x) i) ∧ q ^ 2 ∣ ∑ i, ∑ j, A i j * x i * x j := by
  sorry

/-- **The deterministic step `L(A) ≥ φ(q)` of the proof of Theorem 1.1** (Section 4), stated
for simple `d`-regular graphs with `d ≥ 1`. Let `G` be singular and twin-free with no
stopping set `S` with `3 ≤ |S| ≤ t`, where `d t < n`; let `p, r > d` be primes; and suppose
no null vector mod `p` is both far from constants and heavy (`BadKernel` fails). Then the
number of lifted witnesses `x` mod `q = pr` (`IsLiftedWitness`: reduction mod `p` far from
constants and not heavy, reduction mod `r` far from constants, `A x ≡ 0 (mod q)`,
`xᵀ A x ≡ 0 (mod q²)`) satisfies `L(A) ≥ φ(q)`. -/
theorem totient_le_liftedWitnessCount {n d p r t cap : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) (hd : 1 ≤ d) (hp : p.Prime) (hr : r.Prime)
    (hdp : d < p) (hdr : d < r) (hdt : d * t < n)
    (hsing : IsSingular G) (htw : ¬ HasTwins G) (hst : ¬ HasSmallStopping G t)
    (hbad : ¬ BadKernel G p t cap) :
    (p * r).totient ≤ liftedWitnessCount G p r t cap := by
  sorry

/-- **Janson's simplicity formula, counting form** (Bender–Canfield, Bollobás; the input
to (2.1)). For fixed `d ≥ 1`, `#{simple d-regular graphs on [n]} · (d!)^n / (nd - 1)!!
→ exp (-(d² - 1)/4)` as `n → ∞` with `n d` even; for `d = 3` the limit is `e^{-2}`. -/
theorem tendsto_card_regularGraphs (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => ((regularGraphs n d).card * d.factorial ^ n : ℝ) /
      (n * d - 1).doubleFactorial) (evenAtTop d)
      (𝓝 (Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)))) := by
  sorry

/-- **Estimate (4.5), in the weaker form `o(1/n)`.** There is `δ₀ > 0` such that for every
`0 < δ ≤ δ₀`, `n · P(G_n has a stopping set S with 3 ≤ |S| ≤ δ n) → 0`. -/
theorem stoppingSet_prob_cubic :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 (fun G => HasSmallStopping G ⌊δ * n⌋₊))
        (evenAtTop 3) (𝓝 0) := by
  sorry

/-- **Lemma 5.1 (kernels in the configuration model).** For the configuration model on
`N > 0` vertices (`N` even) and any modulus `ℓ` with `ℓ² ≤ 4N`,
`E |ker_ℓ A(N)| ≤ C^N` with `C = 2⁵ e² √3`. -/
theorem kernel_bound_three {ℓ : ℕ} [NeZero ℓ] {N : ℕ} (hN0 : 0 < N) (hN : Even (N * 3))
    (hℓ : ℓ ^ 2 ≤ 4 * N) :
    pairExp N 3 (fun σ => (kerCount (pairMat σ) ℓ : ℝ)) ≤
      (2 ^ 5 * Real.exp 1 ^ 2 * Real.sqrt 3) ^ N := by
  sorry

/-- **Lemma 7.1, explicit form.** Let `W(a, b) = e(a · b)` be a symmetric nondegenerate
bicharacter on a finite abelian group `Γ` of order `M`, and let `π` be a law on `Γ` that is
`δ`-spread (`IsFar`: every coset of every self-dual subgroup has mass at most `1 - δ`), with
`0 < δ ≤ 1`. Then for `0 ≤ u ≤ 1/2` and all phases `|ζ_a| = 1`,
`|∑ W(a,b) (π_a π_b)^{1-u} ζ_a ζ_b| ≤ (1 - (δ/1000)²)^{min(2u,1-2u)} M^u`,
uniformly in the group. With `M = Q²` and `ζ_a = e(θ_a)` this says
`Λ_u(π) ≤ (1 - (δ/1000)²)^{min(2u,1-2u)}`; at `u = 1/3` it gives Lemma 7.1 with an explicit
`η`. -/
theorem coset_gap {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hfar : IsFar W π δ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (ζ : Γ → ℂ) (hζ : ∀ a, ‖ζ a‖ = 1) :
    ‖∑ a, ∑ b, W a b * (((π a * π b) ^ (1 - u) : ℝ) : ℂ) * ζ a * ζ b‖ ≤
      (1 - (δ / 1000) ^ 2) ^ (min (2 * u) (1 - 2 * u)) * (Fintype.card Γ : ℝ) ^ u := by
  sorry

end SharpSingularity
