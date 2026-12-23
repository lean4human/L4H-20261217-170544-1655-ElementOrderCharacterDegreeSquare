# Shear constraint in the character-degree argument

Over a field of characteristic other than two, let $S_t$ be the matrix with rows $(1,0)$ and $(t,1)$. If the first column of $S_t M S_{-t}$ lies on the line spanned by $(1,k)$ for every $t$, then $M$ is a scalar multiple of $S_k$. Lean verifies both directions and the determinant formula $\det M=M_{00}^2$. This checks the matrix calculation underlying the one-dimensional bound on the automorphism space in the written degree-four argument. [Wilde’s Kourovka question](https://arxiv.org/html/1401.0300v52#p1097.1) · [Prior degree-four argument](https://github.com/lean4human/L4H-20261217-170544-1655-ElementOrderCharacterDegreeSquare/issues/2#issuecomment-7875406283)

For a matrix with rows $(a,b)$ and $(c,e)$, the first column after conjugation is $(a-bt,c+(a-e)t-bt^2)$. The line condition at $0$ gives $c=ka$. Adding the conditions at $1$ and $-1$ and subtracting twice the condition at $0$ gives $2b=0$. The field hypothesis forces $b=0$, and the condition at $1$ then gives $e=a$. Substitution shows that each resulting matrix satisfies the condition for all $t$.

For a check at the first odd prime, over $\mathbb F_3$ take the all-ones matrix and $k=1$. The first columns at $t=0,1,-1$ are $(1,1),(0,0),(2,0)$, so the first two checks pass and the third fails. Over $\mathbb F_2$, the matrix with rows $(0,1)$ and $(0,1)$ has first columns $(0,0)$ and $(1,0)$ at $t=0,1$. Both lie on the line for $k=0$, and the matrix is outside the asserted scalar family. This two-element field has only two test parameters.

## Three distinct test parameters

Lean verifies that only $0$, $1$ and one further field element $u$ are needed, provided $u$ differs from zero and one. The line condition is a quadratic equation in the parameter. Subtract its values at zero and one from its value at $u$ with the appropriate linear weights. The remaining constraint is $bu(u-1)=0$, so $b=0$. The checks at zero and one then give $c=ka$ and $e=a$ as above. This applies in characteristic two over any field with more than two elements.

For example, view the two-element counterexample above as a matrix over the four-element field and set $k=0$. At zero and one the second entry of the first column is zero. For $u$ satisfying $u^2+u+1=0$, that entry is $u+u^2=1$, which fails the third check.

## The commutator in the three-step filtration

When the maximal abelian normal subgroup has type $(2,2,1)$ in the degree-four argument, the successive pieces of the filtration have dimensions two, one and two over the prime field. The two selected lifts have the form $1+L$ and $1+R$. The only successive-block map of $L$ is the column from the middle block to the first block, and the only successive-block map of $R$ is the row from the last block to the middle block. Both lifts may also have arbitrary maps from the last block to the first. [Prior filtration argument](https://github.com/lean4human/L4H-20261217-170544-1655-ElementOrderCharacterDegreeSquare/issues/2#issuecomment-7875406283)

Lean checks $L^2=R^2=RL=0$ for these matrices. The commutator $(1+L)(1+R)(1-L)(1-R)$ is $1+LR$. The only possibly nonzero block of $LR$ is the outer product of the column and row. Lean proves that this block is nonzero and has determinant zero when both the column and row are nonzero. Thus it has rank one, which conflicts with the result above that every nonzero scalar multiple of a shear is invertible. The derivation of the filtration and the existence of these two lifts remain part of the group-theoretic argument.

For example, over $\mathbb F_3$, the column $(1,2)^t$ and row $(2,1)$ give the corner with rows $(2,1)$ and $(1,2)$. Direct multiplication of the four lifts gives this corner even when the direct blocks of $L$ and $R$ have rows $(1,0),(2,2)$ and $(2,1),(1,0)$, respectively. Its determinant is zero modulo three.

## Verification

Run `lean --trust=0 -DwarningAsError=true ShearConstraint.lean` and `lean --trust=0 -DwarningAsError=true TwoPlaneCommutator.lean` with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The audits list `propext`, `Classical.choice` and `Quot.sound`. The remaining steps of the degree-four argument and the general frozen target remain open in Lean. Original files in this directory are available under CC BY 4.0. [Frozen target](../../lean/targets/proposition/Target.lean) · [License](https://creativecommons.org/licenses/by/4.0/)
