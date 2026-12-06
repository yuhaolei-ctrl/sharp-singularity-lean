module

public import SharpSingularity.Main
public import SharpSingularity.Janson.GraphCount

/-!
# Theorem 1.1 conditional on Lemma 3.1 and the witness bounds

Lemma 1.2 (`twinAsymptotic`) is now proved, so the reduction of `Main.lean` needs only the
stopping-set bound and the witness bounds.
-/

@[expose] public section

namespace SharpSingularity

/-- **Theorem 1.1, conditional on Lemma 3.1 and the witness bounds.** -/
theorem singularityAsymptotic_of_stopping_witness (d : ℕ) (hd : 3 ≤ d)
    (h : ∃ δ : ℝ, 0 < δ ∧ δ * d < 1 ∧ StoppingSetBound d δ ∧ WitnessBounds d δ) :
    SingularityAsymptotic d :=
  singularityAsymptotic_of_inputs d (by omega) (twinAsymptotic d hd) h

end SharpSingularity
