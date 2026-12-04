# A proof of the Conformability Conjecture

A total colouring assigns colours to both the vertices and the edges of a graph.
Adjacent vertices, adjacent edges, and each incident vertex and edge must receive
different colours. At a vertex of maximum degree $\Delta$, the vertex and its
$\Delta$ incident edges already need $\Delta+1$ colours.

This repository contains Lean 4 proofs accompanying *A proof of the
Conformability Conjecture* by Guantao Chen, Frederic Folz, and Songling Shan.
For every sufficiently large order $n$, the formalization proves the following
results for finite simple graphs of maximum degree $\Delta$.

| Result | Degree condition | Conclusion |
| --- | --- | --- |
| Theorem 1.1 | $2\Delta\ge n+1$ | The graph admits a total $(\Delta+1)$-colouring exactly when it is admissible. |
| Corollary 1.2 | $2\Delta\ge n-1$ | The graph admits a total $(\Delta+2)$-colouring. |

A graph $H$ of maximum degree $\Delta$ is *conformable* if it has a proper
vertex colouring with $\Delta+1$ colours in which at most
$\sum_{v\in V(H)}(\Delta-d_H(v))$ colour classes have parity opposite to
the order of $H$. Empty colour classes count. A graph is *admissible* if
every subgraph of maximum degree $\Delta$ is conformable and, when $\Delta$
is even, it contains no copy of $K_{\Delta+1}$ with one edge subdivided once.
These subgraphs may have extra edges between their vertices in the host graph.
The same order threshold works for both results.

## Find the proofs

A total colouring restricts to every subgraph. For the converse, extend an
admissible graph by adding edges between nonadjacent vertices of degree below
$\Delta$, keeping the graph admissible. Once the extension is maximal, the
vertices of degree below $\Delta$ form a clique, or the next edge creates
a forbidden subgraph. The proof uses the structure in these two cases to
reduce the colouring problem to one dense core, two dense cores, or a nearly
complete bipartite core. [Necessity](Conformability/MainNecessity.lean) · [Edge addition](Conformability/SecondAddition.lean) · [Structural reduction](Conformability/DenseClique.lean)

To finish a dense core, the proof prescribes for each vertex the colours still
needed on its incident edges. Each colour must be requested an even number
of times in an ordinary core, or equally often on both shores in a bipartite
core. Once the requests satisfy the hypotheses of the prescribed-palette
theorem from the Overfull formalization, that theorem gives the required
edge colouring. [Prescribed palettes](Conformability/Palettes.lean)

| Result | Lean source |
| --- | --- |
| Large-order characterization and total-colouring bound | [Main theorems](Conformability/Publication.lean) · [Definitions](Conformability/Statements.lean) · [Deduction of the corollary](Conformability/Corollary.lean) |
| Theorem 2.4, two dense cores | [Two-core colouring](Conformability/TwoCoreSufficiency.lean) |
| Theorem 2.5, one dense core | [One-core colouring](Conformability/OneCoreSufficiency.lean) |
| Theorem 2.6, a nearly complete bipartite core | [Bipartite-core colouring](Conformability/BipartiteCoreSufficiency.lean) |

## Reproduce the checks

With elan and Git installed, run these commands from the repository root.
The committed toolchain and Lake manifest pin Lean 4.34.1, mathlib, and the
Overfull dependency.

```sh
lake exe cache get
lake build Conformability
lake env lean -DwarningAsError=true checks/MainTheorems.lean
lake env lean -DwarningAsError=true checks/FiniteGraphStatements.lean
lake env lean -DwarningAsError=true Audit.lean
```

The first check verifies the degree inequalities and the common order
threshold. The second applies both results to graphs on arbitrary finite
vertex types. The axiom audit allows only `propext`, `Classical.choice`,
and `Quot.sound`. The original clean build checked 461 project modules and
audited 4,902 local theorem declarations. [Statement checks](checks/MainTheorems.lean) · [Finite graphs](checks/FiniteGraphStatements.lean) · [Axiom audit](Audit.lean) · [Verification record](verification/README.md)

## Citation and credits

Cite the manuscript by Chen, Folz, and Shan for the mathematical results.
When referring to the formalization, include the repository revision you
used. [Citation metadata](CITATION.cff)

The formalization uses mathlib and the prescribed-palette theorem from the
authors’ Overfull companion. That dependency includes Juan Pablo Traverso
Gianini’s formalization of Vizing’s theorem from Lean Pool.
[Overfull companion at the pinned revision](https://github.com/Altifina-Dev/overfull-lean/tree/c9cc8669b7b75c8e002a71966374857ea65efc07) · [Upstream provenance](https://github.com/Altifina-Dev/overfull-lean/blob/c9cc8669b7b75c8e002a71966374857ea65efc07/LeanPool/Vizing/UPSTREAM.txt)
