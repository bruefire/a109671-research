# A109671 auxiliary results and Lean certificates

**The surjectivity conjecture for A109671 remains open in this work.** This repository reports partial structural results and finite certificates. It does not prove that every positive integer, or every power of two, occurs. Mathematical novelty has not been established; pointers to earlier literature and corrections are welcome.

The work builds on Daniel Larsen, *Focusing Sequences and Self-Similarity*, The Fibonacci Quarterly 58 (2020), 231–240 ([paper](https://www.fq.math.ca/Papers/58-3/larsen021620.pdf)). The underlying sequence is imported from the pinned [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) project. Prepared with Codex; the repository owner is `bruefire`.

## Checked structural results

The sequence has `a(1)=1`, `a(2n)=a(n)`, and

```text
a(2n+1) = a(2n−1) − a(n), if a(2n−1)>a(n);
          a(2n−1) + a(n), otherwise.
```

The odd-index recurrence applies for `n≥1`; `a(1)` is the separate initial value. The formal definition also sets `a(0)=0`.

### Fixed offsets after powers of two

For every fixed `k>0`, each parity class of the dyadic exponent is eventually

```text
a(2^(2r+ε)+k) = qε · 3^r + bε,  ε ∈ {0,1},
```

where `qε` is a nonnegative rational and `bε` is an integer with the parity of `a(k)`. The coefficients and the threshold depend on `k`.

Consequences include an eventual integer recurrence

```text
a(2^(m+4)+k) + 3·a(2^m+k) = 4·a(2^(m+2)+k)
```

and the following limitation: for any **fixed even target M** and fixed width K, sufficiently late windows `2^m .. 2^m+K` contain no occurrence of M. These statements are in [Affine.lean](Affine.lean); they do not rule out occurrences at growing offsets.

### Modular coverage

For every `e,m : ℕ`, there is `n>0` such that `a(n) ≡ m (mod 2^e)`. This unconditional theorem uses the verified 3- and 5-seeds, standard 2-adic valuation results, and generation of the odd units by 3 and 5. It is in [Modular.lean](Modular.lean).

Modular coverage is weaker than exact surjectivity. Every finite 2-adic order is also realized, but its odd cofactor is not controlled. For example, `a(513)=80=2^4·5` does not by itself establish an occurrence of 16.

### Focusing and seed classification

Define `Focus(B)` by

```text
2·a(j) ≤ sum_{i=j+1}^{B−1} a(i) + 2, for 0<j<B.
```

Our `Seed(p,B)` requires `B>0`, `6∣B`, `Focus(B)`, `a(B)+1=p`, and `a(B+2)=p`.

For any such seed:

| Condition | Forced value |
|---|---|
| `B ≡ 2 (mod 4)` | `a(B+4)=2p−1` |
| `8∣B` | `a(B+4)=p` |

Thus any other boundary value requires `B≡12 (mod 24)`. This is a **necessary condition**, not a proof of existence in that residue class. [BoundaryClassification.lean](BoundaryClassification.lean) proves the classification using the local fact that `Focus(N)`, even `N≥6`, forces `a(N−4)=1`.

The exact streaming deficit and the boundary evaluation algorithms are proved in [Deficit.lean](Deficit.lean), [Streaming.lean](Streaming.lean), [Boundary.lean](Boundary.lean), and [BoundaryDeficit.lean](BoundaryDeficit.lean). They do not assume the conjecture that dyadic endpoints are record maxima.

## Finite certificates

[FinitePowers.lean](FinitePowers.lean) proves an occurrence of `2^e` for **every `0≤e≤21`**. It uses 21 certified boundary types, with each finite seed construction needing an offset of at most 51,648 (51,649 entries). Every edge is checked with `decide +kernel` through the general rule in [SeedGraph.lean](SeedGraph.lean).

This is a closed finite theorem, not H2 for all exponents. The generator and its numeric inputs are in [certificates](certificates/). The generated Lean proof checks the selected inputs independently; it does not certify every node of the exploratory graph.

## Written consequence not formalized in Lean

The affine result, together with the coefficient-bearing Siegel–Mahler theorem, implies a stronger statement: **for every fixed K, sufficiently late windows `2^m .. 2^m+K` contain no `2^e` with `e≥1`, uniformly over e**.

On the even-valued parity class, an equality would give

```text
(1/b)·2^e − (q/b)·3^r = 1, with q>0 and b odd and nonzero.
```

The S-unit theorem gives finitely many solutions for the fixed coefficients. See [the written proof](notes/fixed-window-and-obstructions.txt) and [Beukers, Theorem 4.1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-diophantineCh4.pdf). **This additional corollary is not yet formalized in Lean and supplies no explicit cutoff.**

## Unproved sufficient conditions and remaining gap

[Reduction.lean](Reduction.lean) retains a checked conditional reduction to odd-prime seeds and exact occurrences of all powers of two. Neither remaining hypothesis is proved.

[BoundaryCriterion.lean](BoundaryCriterion.lean) gives an alternative sufficient condition: every positive odd b not divisible by 3 is `a(B+4)` for some 3-seed B. **That coverage property is unproved**, and no claim is made that it is weaker or easier than the original problem.

[SizeControl.lean](SizeControl.lean) proves that `0<M<q`, `n<2q`, and `a(n)≡M (mod q)` imply `a(n)=M`. Existence of these small representatives is an equivalent reformulation of surjectivity, not a newly solved subproblem.

[NOTE.tex](NOTE.tex) explains the main arguments. The S-unit supplement and the seed classification above are additional to that note. Abstract countermodels in the [supplement](notes/fixed-window-and-obstructions.txt) show why the currently known range-only properties are insufficient; they are **not counterexamples to A109671**.

## Reproduction and verification

Prerequisites: Git, Python 3, and [elan](https://github.com/leanprover/elan). The script uses Lean **4.33.1** and formal-conjectures commit **9097e2f90e66d2f6244209cb1c07f7120d17ec53**, including its pinned Mathlib dependency.

```bash
./reproduce.sh
```

On first use this fetches the pinned dependency and its Mathlib cache into `.deps/`. It then compiles the sequence module and all report modules. An existing checkout of exactly that revision can be supplied:

```bash
FC_DIR=/path/to/formal-conjectures ./reproduce.sh
```

If that dependency is already built, `SKIP_DEPENDENCY_SETUP=1` skips its setup step. The proof files still compile and their axiom reports are checked. Logs go to `build/`.

The finite certificate check used about 15 GB peak memory and several minutes on the development machine; first-time dependency setup needs additional disk and time. Axiom reports for the checked results contain only `propext`, `Classical.choice`, and `Quot.sound`; there is no claim of being axiom-free. No `sorryAx` or native-evaluation axiom is used by these results.

[provenance.json](provenance.json) records source hashes. Dependencies retain their upstream attribution and licenses. This is a research report, not an accepted solution submission or a claim of publication priority.
