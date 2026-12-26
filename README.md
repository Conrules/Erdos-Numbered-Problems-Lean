# Erdős Numbered Problems in Lean

This repository collects Lean 4 proofs and reproducible partial results on graph theory problems from the [Erdős Problems database](https://github.com/teorth/erdosproblems). The results below concern specific parameters. The general numbered questions remain open in the cited sources.

## Problem 112 · Directed Ramsey lower bounds

Let $k(a,3)$ be the least order at which every directed graph contains an independent set of size $a$ or a transitive tournament on three vertices. An independent set has no arcs between distinct members in either direction. A transitive triple is a triple of distinct vertices with arcs $x\to y$, $y\to z$, and $x\to z$. Extra arcs are allowed.

| Parameter | Lower bound | Witness order | Lean theorem |
| --- | ---: | ---: | --- |
| $k(9,3)$ | 61 | 60 | [Bounds112.k9_3](ErdosGraph3/K9.lean) |
| $k(10,3)$ | 68 | 67 | [Bounds112.k10_3](ErdosGraph3/K10.lean) |
| $k(11,3)$ | 79 | 78 | [Bounds112.k11_3](ErdosGraph3/K11.lean) |
| $k(12,3)$ | 86 | 85 | [Bounds112.k12_3](ErdosGraph3/K12.lean) |
| $k(13,3)$ | 103 | 102 | [Bounds112.k13_3](ErdosGraph3/K13.lean) |
| $k(14,3)$ | 110 | 109 | [Bounds112.k14_3](ErdosGraph3/K14.lean) |

Each witness is a cyclic directed graph on $\mathbb Z/N\mathbb Z$. It has the arc $u\to v$ exactly when $v-u$ is in the [listed step set](data/steps112.json). None of the eight steps of the order-60 witness is invertible modulo 60. Restricting a search to sets containing 1 would miss this example.

The [threshold definition](ErdosGraph3/Directed.lean) quantifies over arbitrary relations on a finite type and proves existence of the least threshold. The condition of having an independent set of size at least $a$ is equivalent to having one of size exactly $a$ by taking a subset. This development is standalone and uses the mathematical convention of the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/131344c199ac5f0369632954baeded0994335946/FormalConjectures/ErdosProblems/112.lean).

### What Lean checks

1. [Cyclic.lean](ErdosGraph3/Cyclic.lean) checks that no sum of two steps is a step. This excludes every transitive triple.
2. [Steps.lean](ErdosGraph3/Steps.lean) removes one pair of allowed differences at a time. A set containing a difference $x$ can be translated to contain $0,x$. The remaining vertices must be compatible with both.
3. [Fast.lean](ErdosGraph3/Fast.lean) proves the soundness of a bitwise recursion that selects or skips the largest remaining vertex. The generated proof files split the larger decisions into smaller declarations.
4. The final theorems use `decide +kernel`. Their reported axioms are `propext`, `Classical.choice`, and `Quot.sound`. The proofs use no external solver verdicts and no `native_decide`.

### Reproduction

Use Lean v4.33.1 and the pinned Mathlib revision in [lakefile.toml](lakefile.toml).

```sh
lake update
lake exe cache get
lake build ErdosGraph3.K9
lake build ErdosGraph3.K10
lake build ErdosGraph3.K11
lake build ErdosGraph3.K12
lake build ErdosGraph3.K13
lake build ErdosGraph3.K14
lake build
lake env lean ErdosGraph3.lean
python tools/verify112.py
```

The separate Python check uses only the standard library. It checks the arcs directly and counts all independent sets by size. The Lean files can also be regenerated using `python tools/gen112.py`. Neither Python program is part of Lean's trusted base.

### Context

- [Ihringer, Rajendraprasad and Weinert, *New bounds on the Ramsey number r(Iₘ,Lₙ)*](https://arxiv.org/abs/1707.09556).
- [Orden's December 2026 note](https://cyborgmathematics.com/results/erdos-112-quadratic-upper-bound) gives context on the upper bounds. The [aiXiv index](https://aixiv.online/problems/erdos-112) lists weaker lower bounds from disjoint unions.
- The first three bounds are **independent reproductions** of public constructions. [Jesús Sánchez Santamaría's witness](https://github.com/jsanchezs/erdos-112/blob/main/Witness.lean) uses exactly the same two layers for order 60. Label the layers by $2i$ and $2j+5$ to recover this repository's cyclic coordinates. See also the [restricted maxima](https://github.com/jsanchezs/erdos-112) with one or two cyclic orbits.
- The [order-67 witness in rolottr's collection](https://github.com/rolottr/erdos-112-oriented-ramsey-bounds) is the image of our step set under multiplication by 9 modulo 67. The Lean argument here checks the result independently.

- [Mandrilsquad1441's report](https://github.com/Mandrilsquad1441/erdos-resultados/blob/f4160a170942e920a1e06506a75c815029083999/erdos112/cuerpo_envio.md) gives exactly the order-78 witness here and reports the maximum cyclic orders 67 and 78.

These are AI-assisted research results. No claim of priority, exact values for the general directed Ramsey numbers, peer review or resolution of the full problem is made.

The [Lean index](ErdosGraph3.lean) also lists verified results for Schütte's tournament problem, Erdős 902.
