# Proof guide

The [statement audit](CLAIMS.md) maps each result to a kernel-checked declaration. The guide follows the main proof, including the counting step that rules out **all** smaller tables without assuming a classification of small semigroups.

## Why seven suffices

In [`Layered`](Conjugacy/Refinement.lean), take four units $(l,r)$ with bitwise addition mod 2, two middle elements $m_0,m_1$, and one bottom element $0$. The rules are

$$
(l,r)m_i=m_{l+i},\qquad m_i(l,r)=m_{i+r},\qquad m_i m_j=0 .
$$

Zero absorbs on both sides. The unit $(1,0)$ conjugates $m_0$ to $m_1$. Left and right multiplication can each exchange the pair, using $(1,0)$ and $(0,1)$ respectively. Thus both principal ideals agree. If $m_0$ belonged to a subgroup with inverse $v$, then $m_0^2v=m_0$, contradicting the bottom-layer product. Lean checks the product laws, order and witnesses in `Layered.related`, `Layered.outside` and `Layered.seven`. The same pair works for natural and primary-chain conjugacy via `u_n` and `n_pstar`.

The opposite separation uses the [triangle model](Conjugacy/Reverse.lean). Take the six permutations encoded by $z\mapsto i+(-1)^j z$ modulo 3 and adjoin a **new** global identity. A reflection conjugates the two nonidentity rotations inside the old subgroup. A product that equals the new identity has both factors equal to it. Thus no global unit conjugates the two rotations. This explains why choosing a local subgroup identity in place of a global identity would change the question.

## Why no such counterexample has at most six elements

Suppose $a\ne b$, $a\,H\,b$ and the carrier has at most six elements.

**The subgroup case.** When $a,b$ lie in a common subgroup, trace conjugacy gives subgroup conjugacy. Both idempotent powers are the subgroup identity $e$. The trace witnesses are then mutually inverse units at $e$, so conjugation takes place inside the subgroup of all such local units. The proof allows this subgroup to be larger than the initially given one. See [`tr_group`](Conjugacy/Trace.lean). The same file proves that primary chains imply trace conjugacy on finite carriers by rotating powers through each swap and composing the witnesses.

**The other case.** Assume there is no common subgroup. [`low_of_separate`](Conjugacy/Blocks.lean) rules out $a^2=a$, $a^2x=a$ and $xa^2=a$. For example, a right return would allow recovery from every positive power, so $a^k y=a$ for a suitable $y$. Taking the idempotent power $e$ gives $ea=a$. The powers commute with $a$, so $e\,H\,a$. The group of local units at $e$ would then contain both $a$ and $b$.

Write $X$ for the $H$-class of $a$. Consider those $x$ with $xa\in X$ or $ax\in X$. None belongs to $X$ or equals $a^2$, by substitution into the excluded return equations. For each $t\in X$ there is a left multiplier sending $a$ to $t$, even for $t=a$ by the round trip through $b$. This gives the five distinct elements of `Pair.five`. A third member of $X$ would require seven elements, as [`Pair.only_two`](Conjugacy/Small.lean) proves. Hence $X=\{a,b\}$ and at most three elements can act on either side as above.

**Synchronizing both sides.** A left or right multiplier that takes $a$ into $X$ must act on $X$ as the identity or the exchange. This is `Pair.actions`. To understand [`sync_actions`](Conjugacy/Sync.lean), suppose $s$ exchanges on the left and fixes on the right. Then $s,s^2$ are distinct right fixers. A right exchange $y$ is unique, so $ys=y$ and $y^2$ is either $s$ or $s^2$. But $y^2s=y^2$ would give $y^2a=y^2b$, impossible for either left action. The other mismatch is symmetric.

Now let $x$ be a left exchange and $y$ a right exchange. Among $x,x^2,y,y^2$ a repetition is forced. The mismatches just excluded leave a common exchange or the coincidence $x^2=y^2$. In the latter case [`square_return`](Conjugacy/Return.lean) brings $ax$ back into $X$. Otherwise $a,b,a^2,x,x^2,ax,bx$ are seven distinct elements. Once there is a common exchange $c$, composing on the appropriate side with $c$ toggles the action. The same bound of three forces every action to agree on both sides, as summarized by `Pair.sync`.

**Reversing a product.** The five elements $a,b,a^2,c,c^2$ are distinct. In any factorization $uv=a$ either $u=v$ or one of the two factors belongs to that list. In [`factor_fixed`](Conjugacy/Factor.lean) the case $a^2$ is excluded, the cases $a,b$ use synchronization, and the case $c$ uses the single remaining place outside the list. For instance, if $tc=a$, then $(ct)c=b$. The two elements $t,ct$ differ. At least one belongs to the list, where the product equations reduce the possibilities to $a,b$ and force $ct=a$. The case $c^2$ follows by moving $c$ twice. Thus every primary step out of $a$ returns to $a$. Induction on the whole chain gives [`Pair.isolated`](Conjugacy/Small.lean), even though intermediate steps were never required to stay in $X$.

It follows that primary-chain conjugacy together with $H$ forces subgroup conjugacy through size six. Natural and unit conjugacy imply primary-chain conjugacy. In the reverse direction subgroup conjugacy always gives $H$, natural and primary-chain conjugacy. To obtain **unit** conjugacy at these sizes, two noncommuting elements $x,y$ in the witnessing subgroup provide six distinct elements. Start with the identity, $x,y,xy,yx$ and use $x^2$ if nonidentity, or $xyx$ otherwise. The subgroup exhausts the carrier, so its identity is global. [`reverse_small`](Conjugacy/Reverse.lean) checks this argument by cancellation.

## Lower thresholds and the first-order results

* At size at most four, `Pair.five` already rules out the entire second case. Jack's [five-element example](Conjugacy/Five.lean) attains the first failure for trace. The two middle elements have idempotent power zero and use zero as both trace witnesses. The primary bound above rules out a primary chain between them. The [three-element example](Conjugacy/Otto.lean) uses zero for both Otto witnesses. `otto_small` proves the two-element lower bound directly.
* [`Conventions.lean`](Conjugacy/Conventions.lean) formalizes the alternative positive-length reading. In a two-element null semigroup the nonzero element has no factorization, so it lacks even a loop. A formal identity supplies exactly the missing diagonal.
* For [Problem 9.3](Conjugacy/Refinement.lean), use $U\cap H$ on semigroups without a two-sided zero and equality otherwise. A group with an absorbing element is trivial. Strictness follows from the seven-element example. To distinguish this relation from subgroup conjugacy, replace the bottom element by two left zeros. Each bottom element times anything is itself, a unit on the left preserves a bottom element, and a middle element times a middle or bottom element gives one fixed bottom element. The middle pair survives and there is no two-sided zero.
* For the [antichain](Conjugacy/Antichain.lean), use $U\cap H$ when there are zero or exactly $n+2$ left zeros, and equality otherwise. A left zero $t$ satisfies $ty=t$ for all $y$. In a group, cancellation in this law forces every $y$ to be the identity. The [formula generator](Conjugacy/Count.lean) expresses each fixed count by binding finitely many distinct variables and requiring them to list all left zeros. In the layered model indexed by $m$, the bottom layer has exactly $m+2$ left zeros and there are no others. The middle pair belongs to relation $n$ precisely when $n=m$. This separates every ordered pair of unequal indices. The guard depends on the ambient semigroup. No invariance under taking subsemigroups is assumed.
