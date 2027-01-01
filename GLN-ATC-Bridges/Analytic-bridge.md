בס״ד

# Comparing the two analytic zero clauses

**Scope.** A conditional biconditional for a matched family of local factors. It is independent of both global proof projects. Its formalization does not import either claimed Grand RH theorem.

**Texts compared.** The [OpenAI challenge statement](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/GrandRiemannHypothesis.lean) defines IncompleteRH after deleting finitely many Euler factors. The GLn [functional equation and edge polynomial](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9311-L9329) and [Riemann and GrandRiemann](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23629-L23640) instead use an entire function with poles cleared. These are statements of the targets. An open proof placeholder in a challenge statement is not evidence that the corresponding project has or has not proved the target elsewhere.

## Precise theorem

For residue sizes $q_v$ and Satake multisets $\alpha_v$ put $D_v(s)=\prod_{a\in \alpha_v}(1-aq_v^{-s})$. Keep $v\notin S$. In the pair case take all products of the two Satake multisets, with multiplicity. Suppose the following matching data have been supplied.

1. $E$ is entire and has no zeros on $\Re s\le0$ or $\Re s\ge1$.
2. $H$ is globally meromorphic, analytic and nonzero for $\Re s>1$. In $\Re s>0$ its order is zero or, only at $\Re s=1$, one. In an application $H$ packages the factors that restore the missing places, archimedean factors and the polynomial clearing the poles.
3. For each $\Re s>1$, each retained $D_v(s)$ is nonzero, the product of their inverses converges in the unordered HasProd sense to $x_s\ne0$, and $E(s)=H(s)x_s$.

Then

$$
\boxed{\quad\mathrm{IncompleteRH}(S,\alpha)
  \ \Longleftrightarrow\ \forall s,\ E(s)=0\Longrightarrow \Re s=\tfrac12.\quad}
$$

The left-hand predicate quantifies over a function $L$ on the whole plane with the prescribed Euler product, and integers $k(s)$ giving its orders via a locally nonvanishing analytic factor, with the required zero and pole constraints. The definition AtPlaces in Satake.lean makes the place type and $q_v$ explicit. Its specialization to the challenge uses $V=\mathrm{FinPlace}(F)$ and $q(v)=v.q$. The theorem is parametric in the finite-place indexing. No implicit rewriting of the global representation types is performed.

## Proof

Normalize $E/H$ meromorphically, using the convention that the value at a pole is zero. This point matters since the challenge requires the order identity in a full neighbourhood, including its centre, with integer powers in Lean. On $\Re s>1$ the normalization is ordinary division and gives the prescribed nonzero Euler product. It cannot be the zero germ anywhere, since then the meromorphic identity theorem on the connected plane would contradict its nonzero value at 2. Thus it has a normal form of finite integer order at every point. This proves existence of $L,k$ before imposing any zero location.

Conversely, for *any* witness with the same Euler product and finite orders, uniqueness of HasProd gives $E=HL$ on the right half-plane. The difference vanishes as a meromorphic germ everywhere by the same identity theorem. Additivity of the order gives

$$
\mathrm{ord}_s E=\mathrm{ord}_s H+k(s).
$$

This equality concerns germs, so it does not multiply pointwise values at poles. If the order of $H$ is zero, then $k(s)$ is nonnegative and positive exactly at zeros of $E$. If it is one in the positive half-plane, $E$ is nonzero by the boundary condition, and $k(s)=-1$. Thus the simple pole clause is automatic. All zeros of $E$ are inside the strip by the first hypothesis. These observations give both directions, including the existential witness in the reverse direction.

For fixed matched data any other entire completion satisfying the same Euler constraint with this $H$ coincides with $E$ by analytic uniqueness. This elementary observation explains the universal quantifier over completions in GLn. The checked theorem itself is for one $E$ at a time.

## Checked local facts and remaining requirements

* If $q>1$, $\|a\|\le1$ and $\Re s>0$, then $\|aq^{-s}\|<1$. Thus inserting or deleting a finite product of such inverse local factors cannot itself produce a positive-half-plane zero or pole. The factor and multiset nonvanishing lemmas are checked.
* A singleton edge multiset yields $(s-i\tau)(s-1-i\tau)$. Times an analytic unit, its order in the positive half-plane is zero except for a possible simple zero on the right boundary. This is checked in edge_pair.
* Repetitions matter. For example a doubled clearing factor with a nonzero completed value forces $k=-2$ by the order formula. A double pole is excluded by OpenAI's cuspidal simple-pole clause. One cannot identify that clause wholesale with GLn's more general isobaric-sum statement.
* To apply this to a specific automorphic family one must match the representations and normalization conventions, prove the Euler product factorization, control the local factors at the omitted places, and verify the archimedean unit and pole-multiplicity conditions. The theorem does not produce these identifications. It does not transfer the order-one bound, root numbers, functional equation, functoriality or reciprocity.

See Completion.lean (normalized, order_identity, signs and iff_zero_clause) and Satake.lean (atPlaces_iff, tempered_ne and edge_pair).
