# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Lower Detour Different-Distance Number of Tadpoles (Alsinai and Ahmed, Problem 4.3)

## Original statement

    Let $T(m,n)$ consist of the cycle $C_m$ on labels $c_0,\ldots,c_{m-1}$ and the attached path $c_0,t_1,\ldots,t_n$ of $n$ edges. The detour distance $D_G(u,v)$ is the edge length of a longest simple path with those endpoints, with $D_G(u,u)=0$. A detour different-distance set (DDD set) is a nonempty proper vertex set $S$ such that each vertex outside $S$ has pairwise distinct detour distances to the vertices in $S$. The lower detour different-distance number $\mathrm{dd}_D(G)$ is the least size of a DDD set that is maximal under inclusion.
    
    For cycle labels $x,u$, put $d(x,x)=0$ and $d(x,u)=m-\min(|x-u|,m-|x-u|)$ for $x\ne u$, and set $R_u=d(0,u)$. Form the finite index set $\Lambda$ of triples $\lambda=(C,a,s)$. The permitted cycle parts $C$ are any singleton, any pair of opposite parity for even $m$, and any residue class $\{x\in\{0,\ldots,m-1\}:x\equiv r\pmod q\}$ for an odd divisor $q>1$ of $m$ with $m/q\ge3$ and $1\le r<q$. For each $C$, use $(a,s)=(0,1)$ for an empty tail or any $1\le a,s\le n$ with $s$ odd.
    
    For $a>0$ let $P_\lambda(i)$ be $1$ exactly when both conditions hold, and $0$ otherwise.
    
    1. For every $u\in C$ and cycle label $x\notin C$, $d(x,u)\ne R_x+i$.
    2. For every $u\in C$ with $i>R_u$ and $i\equiv R_u\pmod 2$, one has $i\ge R_u+2a$ and $2s\mid i-R_u-2a$.
    
    Set $L_\lambda=0$ when $a=0$. For $a>0$, set
    $$
    L_\lambda=\sum_{j=0}^{\lfloor(n-a)/s\rfloor}\prod_{k=0}^j P_\lambda(a+ks).
    $$
    Write $C_\lambda=C$, $A_\lambda=\{a+js:0\le j<L_\lambda\}$ and $w_\lambda=|C_\lambda|+L_\lambda$. For $[Q]$ the indicator of $Q$, define
    $$
    E_\lambda=\sum_{\mu\in\Lambda}[w_\lambda<w_\mu][C_\lambda\subseteq C_\mu][A_\lambda\subseteq A_\mu].
    $$
    For indices $\lambda=(C,a,s)$ and $\mu=(C',a',s')$, the last test is automatic when $L_\lambda=0$. Otherwise it requires $L_\mu>0$, $a'\le a$, $a+s(L_\lambda-1)\le a'+s'(L_\mu-1)$, $s'\mid a-a'$, and either $L_\lambda=1$ or $s'\mid s$.
    
    Show that for every $m\ge3$ and $n\ge1$, the set of weights with $E_\lambda=0$ is nonempty and
    $$
    \mathrm{dd}_D\bigl(T(m,n)\bigr)
    =\min_{\lambda\in\Lambda,\ E_\lambda=0}w_\lambda
    =1+\sum_{k=1}^n Z\!\left(\sum_{\lambda\in\Lambda}[w_\lambda\le k] Z(E_\lambda)\right),
    \qquad Z(b)=\left\lfloor\frac{1}{1+b}\right\rfloor.
    $$
    The displayed value must be attained by an inclusion-maximal DDD set and be a lower bound for the size of every inclusion-maximal DDD set.

## Source or original work

    Ammar Alsinai and Hanan Ahmed, Detour different-distance sets in graphs, arXiv:2611.26653v1 (2026), DOI 10.48550/arXiv.2611.26653. §4, p. 13, Problem 4.3, the clause asking for the lower number for tadpoles. Definition 1.1 is on p. 1. Example 1.2 computes the triangle with one pendant edge. The candidate formulas for the full family come from TrureTuring.

## Definitions and assumptions

    The cycle has length $m\ge3$ and the attached path has $n\ge1$ edges. The two parts share only $c_0$.
