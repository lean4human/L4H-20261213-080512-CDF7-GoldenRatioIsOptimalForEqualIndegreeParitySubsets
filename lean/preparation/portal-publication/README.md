# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Optimal exponential base for equal-indegree-parity subsets in tournaments

## Original statement

    For an $n$-vertex tournament $T$, let $A(T)$ be the number of subsets $X$ of its vertex set for which the indegrees of all vertices of $X$ in the induced tournament $T[X]$ have the same parity. Count subsets of every size, including the empty set.
    
    Corollary 1.2 of Sikora and Kuc gives $A(T)\le 2\varphi^n-1$, where $\varphi=(1+\sqrt{5})/2$. Is $\varphi$ the optimal exponential base? Equivalently, for every real $b$ with $0<b<\varphi$ and every real $C$, does there exist a finite tournament $T$ on $n$ vertices such that
    $$A(T)>C b^n?$$

## Source or original work

    Witold Sikora and Piotr Kuc, A parity identity for tournaments and the inducibility of carousels, arXiv preprint, version one, December 2026. Page 14, Question Nine dot Two, part C.

## Definitions and assumptions

    A tournament has exactly one directed edge between any two distinct vertices and has no loops. The indegree of $u$ in $T[X]$ counts the vertices of $X$ with an edge directed to $u$.
