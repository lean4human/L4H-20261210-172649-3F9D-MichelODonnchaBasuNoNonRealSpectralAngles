# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Directed graphs with no attainable non-real spectral angles

## Original statement

    For a finite directed graph $G=(V,E)$, let $\mathcal A(G)$ be its family of compatible real matrices. Following Definition 2.1, let $\Theta(G)$ consist of the angles $\theta\in(0,\pi)$ for which some $A\in\mathcal A(G)$ has $e^{i\theta}$ as a complex eigenvalue. Prove the exact graph-theoretic criterion $\Theta(G)=\varnothing$ if and only if $G$ has no directed simple cycle of length at least two. Equivalently, every strongly connected component must consist of a single vertex.

## Source or original work

    Jonas Michel, Fearghal O’Donncha and Biswajit Basu, Spectral-Angle Realizability in Topology-Constrained Matrix Families, arXiv:2612.12926v1 (8 December 2026). §2.1, the explicitly stated empty-angle case, and Definition 2.1. Propositions 2.2, 2.4 and 4.1 together give the criterion.

## Definitions and assumptions

    The vertex set is $V=\{1,\ldots,N\}$ with $N\ge1$. Self-loops are allowed. An arc $j\to i$ permits $A_{ij}$ to be any real number, including zero and either sign. A missing arc forces $A_{ij}=0$, also on the diagonal. The matrix support may be a proper subset of $E$. Edge weights have no magnitude bounds. The angle lies in the open upper half-plane and the unit modulus is a normalization. Positive scaling within $\mathcal A(G)$ shows that the same angles are attainable at every prescribed positive modulus.
