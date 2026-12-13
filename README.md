# Erdős Problem 1198 in Lean 4: a 2-colouring of ℕ with no monochromatic sums-of-products system

This repository contains a machine-checked Lean 4 / Mathlib proof of `Erdos1198.erdos_1198` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjectures/ErdosProblems/1198.lean)
(tagged `research solved` there, with a `sorry` body).

[Erdős Problem 1198](https://www.erdosproblems.com/1198) asks whether, for every 2-colouring of
$\mathbb{N}$, there is an infinite set $A = \{a_1 < a_2 < \cdots\}$ such that all expressions
$\sum_{j=1}^{k} \prod_{i \in S_j} a_i$ ($k \ge 1$, pairwise disjoint non-empty finite index sets
$S_j$, excluding the single terms $a_i$) have the same colour. The case of singleton $S_j$ is
Hindman's theorem. G. L. Smith, *Partitions and (m and n) sums of products*, J. Combin. Theory Ser. A
72 (1995), 77–94, [doi:10.1016/0097-3165(95)90029-2](https://doi.org/10.1016/0097-3165(95)90029-2),
showed that the answer is **no**. This repository proves that negative answer in the exact
formal-conjectures formulation.

## Layout

| File | Content |
|---|---|
| `Challenge.lean` | the statement, copied verbatim from formal-conjectures, with `sorry` |
| `Solution.lean` | the same statement with a complete proof |
| `comparator.json` | Comparator configuration (axioms `propext`, `Quot.sound`, `Classical.choice`) |
| `formalization.yaml` | provenance, scope, automation and fidelity metadata (v0.4) |

## Proof outline

The proof follows the ultrafilter treatment of Smith's theorem for $m = 2$ in Chapter 17 of
N. Hindman and D. Strauss, *Algebra in the Stone–Čech Compactification* (2nd ed., 2012):

1. **Ultrafilter algebra and a multiplicative idempotent (`ellis_idempotent`, `exists_idempotent_in_FP`).**
   We define ultrafilter addition `uadd` ($p + q$) and multiplication `umul` ($p \cdot q$) on
   $\mathbb{N}$ and prove an Ellis-type lemma giving a multiplicative idempotent in every
   non-empty closed subsemigroup. Given a strictly increasing sequence $b$ with $b_0 \ge 2$, the
   closed subsemigroup $\bigcap_k \overline{\mathrm{FP}(b, k)}$ yields a non-principal
   multiplicative idempotent $p = p \cdot p$ with $\mathrm{FP}(b, k) \in p$ for every $k$. By
   `SP2_mem_uadd`, the set $\mathrm{SP}_2(b)$ of ordered sums of two disjoint finite products from
   $b$ then belongs to $p + p$.
2. **Extracting product systems from $p$ and sum-of-two-products systems from $p + p$.**
   - **Membership in $p$ (`exists_FP_subset_of_idempotent`):** For any set $A \in p$ (where
     $p = p \cdot p$ is a non-principal multiplicative idempotent), iterating the multiplicative
     $A^\star = \{x : x^{-1} A \in p\}$ construction (`mulStar`, `mulStar_mem`) produces a strictly
     increasing sequence $y$ with $y_0 \ge 2$ whose entire finite-products set $\mathrm{FP}(y, 0)$
     lies inside $A$.
   - **Membership in $p + p$ (`exists_SP2_subset_of_idempotent`):** For any set $A \in p + p$, the
     definition of `uadd` gives $B_0 = \{x : (x + \cdot)^{-1} A \in p\} \in p$; combining
     multiplicative $B_0^\star$ steps inside $p$ with the corresponding shifted sets in $p$ yields
     a strictly increasing sequence $y$ with $y_0 \ge 2$ whose sums-of-two-products set
     $\mathrm{SP}_2(y)$ lies inside $A$.
3. **The 7-cell 2-colouring (`erdos1198Coloring`).**
   Positive integers are partitioned into seven cells $A_0, \dots, A_6$ (`mem_seven_cells`) using
   the 2-adic valuation `dBit` and most-significant binary digit `aBit`. Colour `0` is assigned to
   `BSet` $= A_0 \cup A_2 \cup A_4 \cup A_6$ and colour `1` to $A_1 \cup A_3 \cup A_5$. Separate
   elementary arguments show that none of $A_0, A_2, A_4, A_6$ contains any $\mathrm{SP}_2(y)$
   (`no_SP2_in_A0`, `no_SP2_in_A2`, `no_SP2_in_A4`, `no_SP2_in_A6`) and none of $A_1, A_3, A_5$
   contains any $\mathrm{FP}(y, 0)$ (`no_FP_in_A1`, `no_FP_in_A3`, `no_FP_in_A5`).
4. **Case split by colour (`erdos_1198`).**
   Suppose a strictly increasing positive sequence $a$ has all non-trivial sums of disjoint
   products monochromatic of colour `col`. Passing to $b_n = a_{2n} a_{2n+1}$ ensures every
   non-empty product of $b_i$'s is a product of at least two $a_j$'s, so both $\mathrm{FP}(b, 0)$
   and $\mathrm{SP}_2(b)$ receive colour `col`. Choosing $p$ via `exists_idempotent_in_FP`:
   - if `col = 0`, then $\mathrm{SP}_2(b) \subseteq A_0 \cup A_2 \cup A_4 \cup A_6$ implies
     $A_0 \cup A_2 \cup A_4 \cup A_6 \in p + p$; since $p + p$ is an ultrafilter, one cell
     $A_r$ ($r \in \{0, 2, 4, 6\}$) lies in $p + p$, so `exists_SP2_subset_of_idempotent` gives
     $\mathrm{SP}_2(y) \subseteq A_r$, contradicting `no_SP2_in_A0`/`A2`/`A4`/`A6`;
   - if `col = 1`, then $\mathrm{FP}(b, 0) \subseteq A_1 \cup A_3 \cup A_5$ implies
     $A_1 \cup A_3 \cup A_5 \in p$; since $p$ is an ultrafilter, one cell $A_r$
     ($r \in \{1, 3, 5\}$) lies in $p$, so `exists_FP_subset_of_idempotent` gives
     $\mathrm{FP}(y, 0) \subseteq A_r$, contradicting `no_FP_in_A1`/`A3`/`A5`.

An earlier independent Lean proof of the same negative answer, in a slightly different formulation,
is in [plby/lean-proofs](https://github.com/plby/lean-proofs/blob/5c041624ba26288f1867cd6717210b4935ba6ad6/src/latest/ErdosProblems/Erdos1198.lean);
no code was copied from it.

## Checking

```
lake exe cache get
lake build
```

Palomar's Comparator check (Lean default kernel, NanoDa, con-ron) accepts `Solution` against
`Challenge` with Lean `v4.37.0-rc1` and Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`.

## Provenance

The Lean proof was written by AI agents (Gemini and Claude) under the direction of the maintainer
and mechanically checked; no human has reviewed the proof line by line. See `formalization.yaml`.
Licence: Apache-2.0.
