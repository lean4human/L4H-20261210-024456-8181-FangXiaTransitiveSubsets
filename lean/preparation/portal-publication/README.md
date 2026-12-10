# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fang–Xia Conjecture 4.2 on transitive subsets of the symmetric group

## Original statement

    Let $S_n$ be the symmetric group on $\{1,\ldots,n\}$ and let $A_n$ be its alternating subgroup. For $k=\lfloor(n-2)/2\rfloor$, call a subset $Y\subseteq S_n$ $k$-transitive if there is a positive integer $r$ such that for every pair $P,Q$ of ordered set partitions of shape $(n-k,1^k)$, exactly $r$ permutations in $Y$ carry each block of $P$ to the corresponding block of $Q$.
    
    Does there exist a threshold $N$ such that, for every $n\ge N$, every $\lfloor(n-2)/2\rfloor$-transitive subset $Y$ of $S_n$ satisfies $Y=A_n$ or $Y=S_n$?

## Source or original work

    Teng Fang and Binzhou Xia, Tiling the symmetric group by transpositions, arXiv:2506.00360v3 (30 March 2026). Conjecture 4.2, p. 10. The transitivity condition is Definition 1.3 and the paragraph immediately following it, p. 2.

## Definitions and assumptions

    The threshold can be taken to satisfy $N\ge 2$. A partition of shape $(n-k,1^k)$ consists of a first block of size $n-k$ followed by $k$ singleton blocks, with pairwise disjoint blocks whose union is $\{1,\ldots,n\}$. The positive count $r$ may depend on $n$ and $Y$ and is common to all ordered pairs $P,Q$.
