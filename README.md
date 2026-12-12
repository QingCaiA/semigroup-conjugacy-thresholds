# Sharp thresholds for conjugacy in finite semigroups

[中文说明](README.zh-CN.md) · [Proof guide](NOTE.md) · [Statement audit](CLAIMS.md) · [Prior work](PRIORITY.md) · [Verification record](verification/check.txt)

Take two elements of a semigroup that generate the same principal left ideals and the same principal right ideals. Must conjugacy by a unit come from conjugacy **inside a common subgroup**? The first failures occur at **seven elements**. A second seven-element example separates the two relations in the opposite direction.

This repository gives Lean 4 proofs for [Trevor Jack, arXiv:2411.16284v1, Problems 9.1–9.3](https://arxiv.org/pdf/2411.16284v1#page=14). The numbering and definitions refer to that version. The journal full text was unavailable for comparison.

## Exact thresholds

Write $H$ for Green's relation and $G$ for Jack's reflexive subgroup conjugacy. The bound in the second column is the **largest** $n$ such that $R\cap H=G$ on every semigroup of size at most $n$. Each row includes both implications and a failure on the next size. See [`problem91`](Conjugacy/Results.lean#L90).

| Relation $R$ | Largest $n$ | A first failure |
|---|---:|---|
| Otto | 2 | [Three elements](Conjugacy/Otto.lean), Jack Example 4.8 |
| Trace | 4 | [Five elements](Conjugacy/Five.lean), Jack p. 6 |
| Primary conjugacy closed under chains, including zero steps | 6 | [Seven elements](Conjugacy/Results.lean#L53) |
| Natural | 6 | Same pair |
| Unit | 6 | Same pair, plus [a reverse failure](Conjugacy/Reverse.lean#L171) |

**A convention matters.** Section 2 displays primary factors in $S$ and calls the closure transitive. Section 4 uses equivalence classes. With at least one step and both factors strictly in $S$, the third threshold is **1** because the diagonal can fail. On distinct pairs it is still **6**. The table uses the equivalence convention, proved equivalent to allowing factors in $S^1$. [Both readings are formalized.](Conjugacy/Conventions.lean)

## Further consequences

* [Example 4.4 and Theorem 4.1](Conjugacy/Results.lean#L94). The question below order 13 has a negative answer. Under the global-unit convention the first inclusion in Theorem 4.1 of v1 fails as well. These are two separate counterexamples.
* [Problem 9.2](Conjugacy/Results.lean#L111). The five-element table already printed in the source answers the existence question. Five is minimal for $({\sim_{tr}}\cap H)\not\subseteq {\sim_{p^*}}$ with reflexive closure.
* [Problem 9.3](Conjugacy/Refinement.lean#L214). There is a first-order conjugacy strictly below $U\cap H$ and different from $G$. A seven-element example proves strictness and an eight-element example distinguishes it from $G$.
* [An infinite antichain](Conjugacy/Antichain.lean#L92). Every member separately satisfies the requirements of Problem 9.3. This strengthens the existence question in [Araújo et al., Problem 7.16](https://arxiv.org/pdf/2301.04252v3#page=52) by specifying a common upper bound and separating models. The unrestricted existence result and a Lean effort were already [reported for a different construction](https://github.com/the-omega-institute/trureturing/issues/29430#issuecomment-6936627991).

The [priority review](PRIORITY.md) separates earlier examples, earlier results, proof methods and formal verification. **No global priority claim is made.** This is an AI-assisted research note with machine-checked proofs, without an assertion of peer review.

## Reproduce

Install the release in [lean-toolchain](lean-toolchain) and use Python 3.10 or later. There are no external Lean packages or Python dependencies. From the repository root run

```sh
python verify.py
```

The script copies only the source inputs to a clean temporary directory, verifies the toolchain, builds the library, runs the statement and axiom audit, and replays all mathematical declarations through Lean's kernel. Use `--record` to replace the local transcript after success. The individual commands for an ordinary checkout are

```sh
lean --version
lake --version
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

[Recorded run](verification/check.txt) on 2026-12-12 with Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. All commands exited 0. The axiom walk covered 630 declarations. Its union was `propext`, `Classical.choice` and `Quot.sound`. Kernel replay over Init and Std accepted 618 declarations, including 352 theorem declarations. The other 12 entries are Lean-generated compilation helpers, listed by name and confirmed absent from the replay environment. See [trust boundary and counts](CLAIMS.md#verification).
