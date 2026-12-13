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

- ultrafilter addition and multiplication on $\mathbb{N}$, and an Ellis-type lemma giving a
  multiplicative idempotent in every non-empty closed subsemigroup (`ellis_idempotent`);
- inside members of such an idempotent, infinite finite-product systems and sums-of-two-products
  systems (`exists_FP_subset_of_idempotent`, `exists_SP2_subset_of_idempotent`);
- an explicit colouring `erdos1198Coloring`, built from seven cells defined using the 2-adic valuation
  and binary-digit positions, with a separate argument that no cell
  can contain the relevant product or sum system (`no_FP_in_A1`, `no_SP2_in_A4`, …);
- the main theorem passes from a hypothetical monochromatic sequence $a$ to the products
  $a_{2n} a_{2n+1}$ and derives a contradiction.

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
