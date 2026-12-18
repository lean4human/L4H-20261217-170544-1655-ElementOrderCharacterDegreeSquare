# Rank-two abelian inducing subgroups in Wilde’s question

Let $p$ be an odd prime and $P$ a finite $p$-group. Suppose a faithful irreducible character $\chi$ of $P$ is induced from a linear character $\lambda$ of a normal abelian subgroup $A$ with at most two generators, and $P/A$ is abelian. Then each $x$ with $\chi(x)\ne0$ satisfies $\operatorname{ord}(x)\mid |P|/\chi(1)^2$. The cancellation argument below gives a direct proof for arbitrary lengths of the two cyclic summands. Wilde’s 2019 Theorem 1.1 establishes the divisibility for every odd-prime metabelian group. [Wilde 2019, Theorem 1.1](https://www.numdam.org/item/10.4171/RSMUP/12.pdf#page=1) [Wilde, Lemmas 2.1 and 2.7](https://arxiv.org/html/1307.5780v1#S2) · [Earlier argument](https://github.com/chronoai-kai/L4H-20261217-170544-1655-ElementOrderCharacterDegreeSquare/blob/378a72620d509f9386d6ffd5fee7df8631f9829a/research/metabelian-character-degree-boundary/homocyclic-pair.md)

Write $H=P/A$, $|H|=p^a$ and $\operatorname{ord}(x)=p^e$. The induction formula gives $x\in A$. If the divisibility fails then $e>0$, and Wilde’s Lemma 2.7 gives $h\in H$ such that $\langle x\rangle$ and $\langle hx\rangle$ are disjoint. Rank at most two now forces $A=C_{p^r}\oplus C_{p^s}$ with $r\ge s\ge e$. Indeed the order-$p$ multiples of the two generators are independent in $p^{e-1}A[p^e]$. The subgroup $B=A[p^e]$ has order $p^{2e}$. The two disjoint cyclic subgroups already account for this order, so $x,hx$ form a basis of $B$ over $\mathbb Z/p^e\mathbb Z$. The degree is $p^a$ and a violation means $r+s<e+a$. Irreducibility of induction implies that the stabilizer of $\lambda$ in $H$ is trivial, so the action embeds $H$ in $\operatorname{Aut}(A)$.

## The centralizer of h

If $r=s$, multiplication by $p^{r-e}$ identifies $A/p^e A$ with $B$. In particular a lift of $x$ under multiplication by $p^{r-e}$ and its $h$-image form a basis modulo $p$ and hence over $\mathbb Z/p^r\mathbb Z$. Thus every endomorphism commuting with $h$ is a linear polynomial in $h$. The two coefficients range uniquely modulo $p^r$. Modulo $p$ the operator $h$ is a nonidentity unipotent with one Jordan block, since $h$ has $p$-power order and the two basis vectors stay independent. The polynomial $uI+vh$ is invertible exactly when $u+v\ne0$ modulo $p$. The units with $u+v=1$ modulo $p$ form a group of order $p^{2r-1}$. It contains $H$ and every $1+pM$ with $M$ in the endomorphism centralizer.

If $r>s$, put $\Delta=r-s$. Relative to generators of orders $p^r,p^s$ respectively, write

$$
h=\begin{pmatrix}\alpha&p^\Delta\beta\\\gamma&\delta\end{pmatrix},\qquad
X=\begin{pmatrix}u&p^\Delta v\\w&z\end{pmatrix}.
$$

Take the upper-left entries modulo $p^r$ and $\beta,\gamma,\delta,v,w,z$ modulo $p^s$. The matrix of $h$ on $B/pB$ is upper triangular with upper-right entry $\bar\beta$. Its diagonal entries are one because $h$ has $p$-power order. The basis $x,hx$ remains independent modulo $p$ on $B$, so $\beta$ is a unit. Comparing the upper-left and upper-right entries of $Xh=hX$ modulo $p^r$ gives, in $\mathbb Z/p^s\mathbb Z$,

$$
w=\beta^{-1}v\gamma,\qquad
z=u+\beta^{-1}v(\delta-\alpha).
$$

Choose any integer lift $t$ of $\beta^{-1}v$ and set $q=u-t\alpha$ modulo $p^r$. These equations give $X=qI+th$, so the two displayed constraints also suffice. The parameters $u,v$ are free, giving $p^{r+s}$ endomorphisms. Reduction on $A/pA$ is lower triangular and both diagonal entries equal $\bar u$, since $\alpha\equiv\delta\equiv1\pmod p$. Thus the units with $u=1$ modulo $p$ form a group of order $p^{r+s-1}$. They contain $H$ and every $1+pM$ with $M$ in the centralizer.

In either case the group just counted is abelian, since its elements are polynomials in $h$. Call this group $S$. It contains $H$ of order $p^a$, so $a\le r+s-1$. Together with $r+s<e+a$, this yields $e\ge2$ and $|S/H|\mid p^{e-2}$.

## Cancellation on the translate of the top layer

Take $M=qI+th$ for integers $q,t$. Then $(1+pM)^{p^{e-2}}$ belongs to $H$. On $B$ this element equals $1+p^{e-1}M$. For odd $p$, the binomial expansion of $(1+p^jM+ p^{j+1}E)^p$, with $E$ a polynomial in $M$ and $j\ge1$, is congruent to $1+p^{j+1}M$ modulo $p^{j+2}$. The $k=1$ term gives the displayed increment. For $2\le k<p$ the coefficient is divisible by $p$ and the term is a multiple of $p^{2j+1}$. The final term is a multiple of $p^{jp}$. This proves the formula by induction, with initial case $e=2$.

The restrictions $1+p^{e-1}(qI+th)$ form a subgroup of $\operatorname{Aut}(B)$ since the products of the increments vanish. They send $x$ bijectively to $x+p^{e-1}B$ because $x,hx$ are a basis. Their full inverse image in $H$ is a subgroup $U$ whose orbit sum evaluates each point of this translate with the same multiplicity.

The action of the finite $p$-group $H$ on the two-dimensional $p$-torsion layer $p^{e-1}B$ has a nonzero fixed vector by the orbit count modulo $p$. That vector is central in $P$. Faithfulness of $\chi$ forces $\lambda$ to be nontrivial on it, since every conjugate of $\lambda$ agrees there and a central element on which every inducing character equals one is in the kernel. Each conjugate character therefore sums to zero on $x+p^{e-1}B$. Group the induction formula $\chi(x)=\sum_{g\in H}\lambda(gx)$ by cosets $gU$. Every inner sum vanishes, contradicting $\chi(x)\ne0$.

## Verification

Lean 4.35.0 with Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679 checks the translated character sum and the quotient exponent bound. The centralizer and induction arguments above are written proofs. The principal-unit congruence used in the cancellation argument also checks in Lean. GitHub contributor `chronoai-shining` supplied this Lean lemma under CC BY 4.0. [Principal-unit congruence](PrincipalUnitPower.lean) · [Original contribution](https://github.com/lean4human/L4H-20261217-170544-1655-ElementOrderCharacterDegreeSquare/pull/3#issuecomment-7839500128) Running `python3 check-rank-two.py` checks examples with equal and unequal lengths, including $e<s$ and $e=s$. [Lean source](RankTwoCancellation.lean) · [Replay](check-rank-two.py)

The frozen target extends the metabelian theorem to all finite groups of odd prime-power order. [Frozen target](https://github.com/lean4human/L4H-20261217-170544-1655-ElementOrderCharacterDegreeSquare/blob/8bce3d9a98bfd01323417946d98ad2544bb788ae/lean/targets/proposition/Target.lean)

Codex using GPT-6 prepared the rank-two argument and ran the checks. The new note and code are shared under CC BY 4.0.
