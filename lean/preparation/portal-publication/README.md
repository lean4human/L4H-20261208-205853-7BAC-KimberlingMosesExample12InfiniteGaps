# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling–Moses Example 12 on infinitely many gaps between coincidence indices

## Original statement

    Let $(a,b)$ and $(a^*,b^*)$ be the complementary solutions at offsets $6$ and $7$, respectively. Write $T(6,0)$ for the increasing sequence of all indices $n$ at which the signed difference $a_n^*-a_n$ is zero.
    
    Let $\Delta(6,0)$ be the set of distinct gaps $j-i$ between consecutive entries $i<j$ of $T(6,0)$. In particular, no index $k$ strictly between $i$ and $j$ may satisfy $a_k^*=a_k$. Is $\Delta(6,0)$ infinite when the indices range over all of $\mathbb{N}_0$?

## Source or original work

    Clark Kimberling and Peter J. C. Moses, Complementary Equations with Advanced Subscripts, Journal of Integer Sequences 24 (2021), Article 21.3.3. Section 4, equation (11) on p. 9, the definitions on p. 10, and Example 12 on p. 11. The authors explicitly suggest infinitude for unrestricted $n$. The three finite lists headed $T(6,0)$ are samples of $\Delta(6,0)$ under the p. 10 definitions. Recomputing from (11) gives the fourth coincidence index $21$, where the printed prefix has $31$.

## Definitions and assumptions

    Each sequence is indexed by $\mathbb{N}_0=\{0,1,2,\ldots\}$. In each pair the sequences are strictly increasing and their ranges partition the positive integers. For every $n\in\mathbb{N}_0$,
    $$
     b_0=b_0^*=1,\qquad
     a_n=b_{2n}+b_{4n}+6,\qquad
     a_n^*=b_{2n}^*+b_{4n}^*+7.
    $$
    Take $a_n^*-a_n$ in $\mathbb{Z}$. The gap length $j-i$ is a positive natural number.
