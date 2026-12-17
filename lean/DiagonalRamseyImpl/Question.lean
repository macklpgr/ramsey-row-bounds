module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential growth of the two-colour diagonal Ramsey numbers

A host has red graph `G` and blue graph `Gᶜ`. The bound below asks for a red
or a blue clique of exactly `k` vertices in every host above the threshold.
-/

@[expose] public section

namespace DiagonalRamseyImpl

/-- An eventual upper bound on the base in Erdős problem 77. -/
def EventualUpper (b : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → b ^ k < (n : ℝ) + 1 →
    ∀ G : SimpleGraph (Fin n), ∃ S : Finset (Fin n), G.IsNClique k S ∨ Gᶜ.IsNClique k S

end DiagonalRamseyImpl
