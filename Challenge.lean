module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Erdős Problem 1198

If $\mathbb{N}$ is $2$-coloured, must there exist an infinite set $A=\{a_1<a_2<\cdots\}$ such that
all expressions $\sum_{j=1}^{k}\prod_{i\in S_j}a_i$ ($k\geq 1$, pairwise disjoint nonempty finite
sets of indices $S_1,\ldots,S_k$, excluding the trivial expressions $a_i$) have the same colour?
The answer is no: a counterexample was given by Smith (1995).

The statement is copied verbatim from `FormalConjectures/ErdosProblems/1198.lean` in
`google-deepmind/formal-conjectures` (commit `8d74a57aadafa82413b97f04af34c2b363427eef`), where it
is tagged `research solved`.

*Reference:* G. L. Smith, *Partitions and ($m$ and $n$) sums of products*, J. Combin. Theory
Ser. A **72** (1995), 77–94.
-/

@[expose] public section

open Finset

namespace Erdos1198

/-- **Smith (1995).** There is a $2$-colouring of $\mathbb{N}$ for which no strictly increasing
positive sequence has all non-trivial sums of products of disjoint index blocks monochromatic. -/
theorem erdos_1198 :
    ¬ ∀ c : ℕ → Fin 2, ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ ∃ col : Fin 2,
      ∀ (k : ℕ) (S : Fin k → Finset ℕ), 0 < k → (∀ j, (S j).Nonempty) →
        Pairwise (fun j j' => Disjoint (S j) (S j')) → ¬ (k = 1 ∧ ∀ j, #(S j) = 1) →
        c (∑ j, ∏ i ∈ S j, a i) = col := by
  sorry

end Erdos1198
