# Positive signal senders for triangles in graphs without four-cliques

This Lean 4 project formalizes [Zhonghan Wang, *Positive signal senders for triangles in graphs without four-cliques*, v1.1.0](https://github.com/Wangzhonghan311/triangle-senders/blob/f53cdda9c1dfe157ce4acb4268d3e8ed2e931ec4/main.tex). The main result excludes a forced agreement of two distinct edge colours in every four-clique-free graph on at most eighteen vertices. It applies to incident as well as disjoint edges. This is a question about how small a signal sender can be in graph Ramsey theory.

## Statements

* `TriangleSenders.separate` gives a red-blue colouring separating the two specified edges and avoiding every monochromatic triangle.
* `TriangleSenders.sender_order` gives the lower bound nineteen for a four-clique-free positive sender.
* `TriangleSenders.six_copies` takes a positive sender of order n with disjoint terminals. The six copies have the prescribed terminal identifications, disjoint fresh interiors and exactly the union of their edge sets. Their union is four-clique-free, has no valid colouring and has order 6n − 13, hence at least 101. The last bound applies only to this construction. It gives no general lower bound of 101 on the edge Folkman number.

[Challenge.lean](Challenge.lean) gives an independent specification. The three statement holes there serve only as Comparator targets. [Solution.lean](Solution.lean) and its imports contain all proofs and do not import the specification. The two labels are truth and falsity, represented by a symmetric predicate on vertex pairs. Its values on nonedges are immaterial. The symmetry, irreflexivity and explicit prohibition of a four-clique are fields of `Graph`.

## Proof

The argument takes the centre lift from the paper and changes the counting step. It therefore checks a smaller set of comparisons.

1. In a smallest counterexample, each vertex outside the terminal endpoints has degree at least eight. Otherwise delete it, separate the edges by induction and use a cut of its triangle-free link missing at most one edge. Orient the two sides to avoid a monochromatic triangle on that edge. [Links.lean](TriangleSenders/Links.lean) proves the cut statement on all labelled seven-vertex links by evaluating the 21 edge bits in parallel. Smaller links are padded with isolated vertices.
2. For a centre v, colour its link blue and its spokes red. An outer scheme selects oriented red edges, at most one per pivot. An edge from the link to pivot x is blue exactly when its link endpoint sees the vertex chosen by x. The constraints in [Lift.lean](TriangleSenders/Lift.lean) rule out each possible monochromatic triangle. One may additionally turn any one spoke blue since the other spoke of a triangle through v remains red.
3. Each outer graph on at most nine vertices either satisfies the scheme conditions in [Reduce.lean](TriangleSenders/Reduce.lean) or is the balanced complete tripartite graph on nine vertices. Only comparisons involving an **outer edge** are needed. Against a cross edge with outer endpoint z, one blue row with z unused and any red row suffice. Alternatively, two rows that assign the same pivot target to z and differ on the outer edge suffice. No comparison of two cross-edge types is required.
4. In a counterexample of order n, centring at either endpoint of a terminal ab leaves at least nine outer vertices. Indeed, one scheme would already separate the edges by choosing whether to turn the spoke ab blue. Consequently d(a), d(b) ≤ n − 10. Let M consist of vertices adjacent to neither a nor b and let C be their common neighbours. Then |M| = n − d(a) − d(b) + |C| ≥ 20 − n + |C|. If an internal v lies in M, ab is an outer edge for v. Its outer graph has at most nine vertices by step 1 and must be exceptional by step 3. Hence |C| ≥ 2 and v sees every other member of M, since the ends of an edge dominate the exceptional graph. Every internal member of M has this property. The remaining members are among the endpoints of the other terminal, so M is a clique. This is impossible since |M| ≥ 4. Thus |M| ≤ 2. Equality throughout forces n = 18 and d(a) = d(b) = 8. The nine outer vertices for a again form the exceptional graph. Its three disjoint triangles force b to miss at least three of those vertices, contradicting |M| ≤ 2. [Count.lean](TriangleSenders/Count.lean) proves the inequalities without requiring disjoint terminals.
5. [Gluing.lean](TriangleSenders/Gluing.lean) localizes any possible four-clique in one copy and restricts a hypothetical valid colouring to all six copies. The terminal equalities force the three edges of the initial triangle to have the same colour.

## Finite verification

A natural-number mask stores one Boolean per graph, with its meaning proved by `Nat.testBit` lemmas in [Bits.lean](TriangleSenders/Bits.lean). The syntax extension in [Literal.lean](TriangleSenders/Literal.lean) builds ordinary expressions from small natural-number literals. Every computed assertion is checked by kernel reduction. Parsing, generation, the ordering of the records, the count of isomorphism classes and external code are outside the logical assumptions.

[Cover.lean](TriangleSenders/Cover.lean) proves `Grid.exhaustive` for an arbitrary four-clique-free graph on nine labelled vertices. Induct on its number of nonisolated vertices. Remove all edges at one active vertex, identify the result with a row by induction, then swap the isolated vertex into slot eight. The checked table puts all rows with isolated vertices among the first 6,431. For each of these rows, the eight possible incidences of the last vertex are varied independently. The only excluded extensions already contain a four-clique through that vertex. [RouteProof.lean](TriangleSenders/RouteProof.lean) proves that every output position in a network of mask shifts and selections reads a single input row, uniformly over all edges. [Extension.lean](TriangleSenders/Extension.lean) checks each required extension against that row under a verified permutation. Duplicated or redundant rows would be harmless.

The [corrected scheme evidence](https://github.com/Wangzhonghan311/triangle-senders/blob/f53cdda9c1dfe157ce4acb4268d3e8ed2e931ec4/evidence/schemes9.txt.gz) is repacked into 51 slots per ordinary row, repeating existing schemes as needed. Slot values only select actual edges. [Eval.lean](TriangleSenders/Eval.lean) checks scheme safety and every required comparison. [Join.lean](TriangleSenders/Join.lean) turns those checks into the scheme hypotheses for the actual graph, while [Represent.lean](TriangleSenders/Represent.lean) verifies the exceptional row directly.

## Reproduction

Use the committed Lean toolchain and Mathlib manifest. After making the pinned dependencies available, run these commands in the project root.

```sh
lake build
lake env lean Audit.lean
lake comparator --json
```

The first two commands build and display the three theorem types and their transitive axioms. The last command uses the Comparator environment, including its Linux sandbox. A local build is separate from the Palomar service's own review. The expected proof axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Attribution

The source preprint and scheme data by Zhonghan Wang (project maintainer) are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Changes include relabelling and reordering the graphs, encoding schemes in bit masks, adding extension witnesses and replacing the final case analysis. The Lean source is distributed under Apache-2.0. OpenAI Codex developed the formal proof and generated the certificate representation. See [formalization.yaml](formalization.yaml) for scope and provenance.
