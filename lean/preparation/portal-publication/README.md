# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting liftable representatives in a Gold linear equivalence class

## Original statement

    For each Gold linear equivalence class in the stated range, determine which reduced representatives are liftable and how many distinct reduced polynomials are liftable.
    
    Use the unique linearized expressions $A_a(x)=\sum_{j=0}^{m-1}a_jx^{2^j}$ and $B_b(x)=\sum_{j=0}^{m-1}b_jx^{2^j}$. Let $\mathcal I\subseteq K^m$ be the set of coefficient tuples $a$ for which $A_a$ is bijective and put $H_a=G_s\circ A_a$. For $a\in\mathcal I$, define rows in $K^m$ by
    $$
    \ell_{a,x,j}=\sum_{y\in K} H_a(y)^{2^j}(x-y)^{q-2}\quad(x\in K),\qquad
    e_{z,j}=z^{2^j}\quad(z\in K^\times),\qquad 0\le j<m.
    $$
    For $a,b\in\mathcal I$, establish that the reduced representative of $B_b\circ H_a$ is liftable exactly when $\sum_{j=0}^{m-1}\ell_{a,x,j}b_j\ne 0$ for every $x\in K$.
    
    Let $S$ range over subsets of the disjoint union $K\sqcup K^\times$. Write $r_a(S)$ for the dimension over $K$ of the span of the selected rows, taking $\ell_{a,x}$ from the first copy and $e_z$ from the second. Let $D$ count those $a\in\mathcal I$ for which, for every $x,y,z\in K$, the relation $H_a(x)+H_a(y)=H_a(z)$ implies $G_s(x)+G_s(y)=G_s(z)$. Prove that $D>0$ and that the requested number $N_{m,s}$ satisfies
    $$
    N_{m,s}=\frac{1}{D}\sum_{a\in\mathcal I}
          \sum_{S\subseteq K\sqcup K^\times}(-1)^{|S|}q^{m-r_a(S)}.
    $$
    Here $D$ is the number of pairs of invertible linear maps that fix the Gold function under the two-sided action.

## Source or original work

    Daniele Bartoli and Pantelimon Stănică, Reduced APN permutations and a disproof of the Galois-ring lifting conjecture, arXiv version three. The last paragraph of Section Eight, page twenty-three, poses the distribution question and points to counting the representatives.

## Definitions and assumptions

    Let $m\ge 2$ be odd, let $s\ge 1$ with $\gcd(s,m)=1$, and put $q=2^m$ and $K=\mathbb F_q$. Write $G_s(x)=x^{2^s+1}$. Its linear equivalence class consists of the functions $B\circ G_s\circ A$ with $A$ and $B$ invertible $\mathbb F_2$-linear maps on $K$. In this range each class member is an APN permutation. APN means the maximum cardinality of a fiber of $x\mapsto f(x+t)+f(x)$, taken over all $t\in K^\times$ and all target values in $K$, is two.
    
    Each class member has a unique reduced polynomial $P\in K[X]$ of ordinary degree less than $q$. A coefficientwise lift has coefficients reducing to those of $P$ modulo the maximal ideal $(2)$ of $\operatorname{GR}(2^k,m)$. Call $P$ liftable if it admits a coefficientwise permutation lift for some integer $k>1$. By the lifting criterion this is equivalent to $P'(x)\ne 0$ for all $x\in K$, in which case every coefficientwise lift is a permutation at every $k>1$.
    
    In even dimensions $m\ge 2$ and for $s\ge 1$ coprime to $m$, the Gold exponent $2^s+1$ and the multiplicative group order $2^m-1$ are both divisible by three. The Gold power is then not a permutation, and its class has zero liftable representatives.
