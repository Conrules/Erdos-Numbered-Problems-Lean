# Erdős Numbered Problems in Lean

**40 distinct Erdős problems have Lean proofs in this repository.** The count includes bounds, special cases, equivalences and conditional results. A row records progress on one numbered problem. It does not imply a complete solution or a claim of priority.

[77](https://www.erdosproblems.com/77) · [85](https://www.erdosproblems.com/85) · [86](https://www.erdosproblems.com/86) · [87](https://www.erdosproblems.com/87) · [112](https://www.erdosproblems.com/112) · [159](https://www.erdosproblems.com/159) · [544](https://www.erdosproblems.com/544) · [545](https://www.erdosproblems.com/545) · [552](https://www.erdosproblems.com/552) · [555](https://www.erdosproblems.com/555)  
[558](https://www.erdosproblems.com/558) · [560](https://www.erdosproblems.com/560) · [562](https://www.erdosproblems.com/562) · [563](https://www.erdosproblems.com/563) · [564](https://www.erdosproblems.com/564) · [567](https://www.erdosproblems.com/567) · [568](https://www.erdosproblems.com/568) · [572](https://www.erdosproblems.com/572) · [576](https://www.erdosproblems.com/576) · [600](https://www.erdosproblems.com/600)  
[609](https://www.erdosproblems.com/609) · [614](https://www.erdosproblems.com/614) · [627](https://www.erdosproblems.com/627) · [667](https://www.erdosproblems.com/667) · [714](https://www.erdosproblems.com/714) · [766](https://www.erdosproblems.com/766) · [810](https://www.erdosproblems.com/810) · [811](https://www.erdosproblems.com/811) · [812](https://www.erdosproblems.com/812) · [902](https://www.erdosproblems.com/902)  
[934](https://www.erdosproblems.com/934) · [1011](https://www.erdosproblems.com/1011) · [1013](https://www.erdosproblems.com/1013) · [1029](https://www.erdosproblems.com/1029) · [1030](https://www.erdosproblems.com/1030) · [1104](https://www.erdosproblems.com/1104) · [1157](https://www.erdosproblems.com/1157) · [1158](https://www.erdosproblems.com/1158) · [1159](https://www.erdosproblems.com/1159) · [1178](https://www.erdosproblems.com/1178)

## Proof index

The numbers above open the problem statements. The final column opens a representative theorem in its Lean source file. [ErdosGraph3.lean](ErdosGraph3.lean) collects the results and checks their dependencies.

| Problem | Selected result | Lean theorem |
| ---: | --- | --- |
| [#77](https://www.erdosproblems.com/77) | An equivalent limit problem for diagonal Ramsey numbers | [`erdos77_iff_zero`](ErdosGraph3/RamseyInverseEndpoint.lean#L30) |
| [#85](https://www.erdosproblems.com/85) | One-step monotonicity of the degree threshold for a four-cycle on explicit intervals | [`erdos85_range_four`](ErdosGraph3/StarPlateau.lean#L116) |
| [#86](https://www.erdosproblems.com/86) | Stability bounds for two-colourings of cube edges | [`erdos_86_directional_stability`](ErdosGraph3/CubeDirectionalExact.lean#L20) |
| [#87](https://www.erdosproblems.com/87) | Ramsey bounds under chromatic, vertex and edge conditions | [`erdos_87_nineteen`](ErdosGraph3/ChromaInterpolateFraction.lean#L30) |
| [#112](https://www.erdosproblems.com/112) | A directed Ramsey lower bound of 110 for the parameter (14, 3) | [`k14_3`](ErdosGraph3/K14.lean#L12302) |
| [#159](https://www.erdosproblems.com/159) | An asymptotic upper bound for the Ramsey number of a four-cycle versus a clique | [`erdos159_log`](ErdosGraph3/BookDegreeResult.lean#L34) |
| [#544](https://www.erdosproblems.com/544) | A common subsequence with divergent but sublinear gaps in R(3, k) | [`erdos_544_joint`](ErdosGraph3/TriangleWindowsResult.lean#L43) |
| [#545](https://www.erdosproblems.com/545) | A conditional reduction for a clique with at most three extra edges | [`erdos_545_family`](ErdosGraph3/RigidSystemsTest.lean#L44) |
| [#552](https://www.erdosproblems.com/552) | The two-term asymptotic for a four-cycle versus a star in part (i) | [`erdos552_asymptotic`](ErdosGraph3/StarPlaneLimit.lean#L46) |
| [#555](https://www.erdosproblems.com/555) | The quadratic asymptotic for multicolour four-cycle Ramsey numbers | [`square_limit`](ErdosGraph3/EvenRamseyLimit.lean#L30) |
| [#558](https://www.erdosproblems.com/558) | The cubic asymptotic for the multicolour Ramsey number of K₃,₃ | [`erdos558_three`](ErdosGraph3/BipartiteCubicLimit.lean#L29) |
| [#560](https://www.erdosproblems.com/560) | A lower bound on the size Ramsey number of a balanced complete bipartite graph | [`eventual`](ErdosGraph3/BicliqueLowerLimit.lean#L27) |
| [#562](https://www.erdosproblems.com/562) | Equivalence of the fixed-uniformity statement and the double-exponential lower bound in #564 | [`fixed_iff`](ErdosGraph3/RamseyEquivalentAll.lean#L22) |
| [#563](https://www.erdosproblems.com/563) | An inverse formulation using a density threshold | [`inverse`](ErdosGraph3/SkewInverseThreshold.lean#L46) |
| [#564](https://www.erdosproblems.com/564) | An equivalent persistence condition for the triple Ramsey lower bound | [`double_iff_persistent`](ErdosGraph3/SplitTrialPersistent.lean#L48) |
| [#567](https://www.erdosproblems.com/567) | A linear Ramsey bound for H₅ against targets satisfying degeneracy conditions | [`erdos_567_h5_full_log`](ErdosGraph3/RareDualLinear.lean#L65) |
| [#568](https://www.erdosproblems.com/568) | A conditional bound for targets without isolated vertices | [`erdos_568_all`](ErdosGraph3/PiecesGeneral.lean#L23) |
| [#572](https://www.erdosproblems.com/572) | A lower bound of order n^(6/5) for the ten-cycle extremal number | [`erdos_572_five`](ErdosGraph3/EvenTwistResults.lean#L42) |
| [#576](https://www.erdosproblems.com/576) | A lower bound of order n^(3/2) for the three-dimensional cube | [`erdos_576_lower`](ErdosGraph3/CubeFibresLower.lean#L41) |
| [#600](https://www.erdosproblems.com/600) | Persistent gaps between the thresholds for edges in two and three triangles | [`beyond_double`](ErdosGraph3/BooksBeyond.lean#L65) |
| [#609](https://www.erdosproblems.com/609) | A quadratic bound on the length of a short monochromatic odd cycle | [`erdos609_leading`](ErdosGraph3/OddSharp.lean#L97) |
| [#614](https://www.erdosproblems.com/614) | The missing-edge asymptotic above a logarithm-squared threshold | [`erdos614_asymptotic`](ErdosGraph3/InducedTransitionLimit.lean#L61) |
| [#627](https://www.erdosproblems.com/627) | A convergence criterion for the independence–clique product problem | [`erdos627_iff`](ErdosGraph3/RatioAreaTriples.lean#L50) |
| [#667](https://www.erdosproblems.com/667) | A lower bound on the number of strict increases of the local colouring exponent | [`combined`](ErdosGraph3/LocalIncrementsCombined.lean#L62) |
| [#714](https://www.erdosproblems.com/714) | A lower bound for the K₃,₃ extremal number | [`erdos_714_three`](ErdosGraph3/NormPairThree.lean#L55) |
| [#766](https://www.erdosproblems.com/766) | Strict monotonicity in part (ii) for the variable-pattern forcing number | [`ii`](ErdosGraph3/ForcingStrict.lean#L83) |
| [#810](https://www.erdosproblems.com/810) | An edge bound of (1/4 + o(1))n² for rainbow four-cycles with linearly many colours | [`linear_palette`](ErdosGraph3/RainbowCutQuarter.lean#L19) |
| [#811](https://www.erdosproblems.com/811) | Rainbow copies for a family of nine-edge graphs in balanced colourings | [`erdos811_nine`](ErdosGraph3/FiveNine.lean#L40) |
| [#812](https://www.erdosproblems.com/812) | A positive proportion of large consecutive diagonal Ramsey ratios | [`erdos_812_positive_share`](ErdosGraph3/GapDensityTenth.lean#L41) |
| [#902](https://www.erdosproblems.com/902) | A lower bound for Schütte’s tournament function | [`uniform_77215008`](ErdosGraph3/SchutteNine.lean#L24) |
| [#934](https://www.erdosproblems.com/934) | A cubic upper bound in the line-diameter-three case | [`h_three_149`](ErdosGraph3/LineRefined.lean#L54) |
| [#1011](https://www.erdosproblems.com/1011) | A lower bound for the twelve-colour edge threshold | [`twelve_1962_balanced`](ErdosGraph3/TriangleCoverV.lean#L107) |
| [#1013](https://www.erdosproblems.com/1013) | Edge counts in a family of triangle-free graph constructions | [`trajectoryV_seed`](ErdosGraph3/ParityTrajectoryV.lean#L53) |
| [#1029](https://www.erdosproblems.com/1029) | An explicit second term in a diagonal Ramsey lower bound | [`second_term`](ErdosGraph3/GapSpencerSix.lean#L37) |
| [#1030](https://www.erdosproblems.com/1030) | A factor-24 upper bound comparing a near-diagonal Ramsey number with the diagonal | [`near_diagonal`](ErdosGraph3/GapTraceOff.lean#L29) |
| [#1104](https://www.erdosproblems.com/1104) | Triangle-free graphs of chromatic number at least ten from order 498 | [`ten_from_498`](ErdosGraph3/ParityV132Family.lean#L88) |
| [#1157](https://www.erdosproblems.com/1157) | An exact formula for a range of forbidden hypergraph configurations | [`exact_quotient`](ErdosGraph3/ConfigQuotient.lean#L36) |
| [#1158](https://www.erdosproblems.com/1158) | A uniform second-order upper bound for complete partite hypergraphs | [`uniform_second`](ErdosGraph3/PartiteSecondAnswer.lean#L30) |
| [#1159](https://www.erdosproblems.com/1159) | A logarithmic bound on line intersections of a blocking set in a projective plane | [`erdos_1159_explicit`](ErdosGraph3/PlaneWeightsOrder.lean#L37) |
| [#1178](https://www.erdosproblems.com/1178) | An asymptotic upper bound of (1/18 + o(1))n² in the (7, 4) case | [`upper`](ErdosGraph3/ShadowUpper.lean#L30) |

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
