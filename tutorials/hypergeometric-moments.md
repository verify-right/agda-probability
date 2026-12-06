# Moments of overlap with a fixed set

Choose two of four positions uniformly, and let `X` be the number chosen from
a fixed set of two positions. The six choices have overlap counts

```text
0, 1, 1, 1, 1, 2.
```

Their total is `6`, so `E[X] = 6 / 6 = 1`. What is the average of
`C(X, 2)`? Only the choice containing both marked positions contributes, so
it is `1 / 6`.

For `n` positions, a fixed set `A`, and a uniform `w`-subset `V`, let
`X = |A ∩ V|`. For `k ≤ w`, count pairs `(S, V)` with
`S ⊆ A ∩ V` and `|S| = k` in two ways. For each `V` there are `C(X, k)`
choices of `S`. Alternatively, choose `S` in `C(|A|, k)` ways, then choose
the remaining `w − k` members of `V` from the other `n − k` positions. Thus

```text
Σ_{|V|=w} C(|A ∩ V|, k) = C(|A|, k) C(n − k, w − k).
```

Dividing by `C(n, w)` gives the binomial moment of `X` when the shell is
nonempty. Multiplying it by `k!` gives the falling-factorial moment. This
argument uses sampling without replacement; it does not assume coordinate
independence.

[HypergeometricMoments.agda](../src/Probability/HypergeometricMoments.agda)
proves the count as `overlap-binomial-moment-n`, writing `w = k + r`. `overlap-binomial-moment-general` removes the assumption `k ≤ |A|`: when
it fails, both sides vanish. The proof evaluates the existing overlap histogram,
shifts away terms below `k`, applies the nested-subset identity, and sums by
Vandermonde's convolution. The small example above is checked by computation.
These are exact finite counting statements; asymptotic tail bounds are separate.

For the same example, the reciprocal moment is
`(1 + 4·(1/2) + 1/3)/6 = 5/9`. More generally, suppose `a` positions
are marked, `b` are unmarked and `r` positions are sampled. The weight of
overlap `j` is `C(a,j) C(b,r−j)`. Multiplying its contribution to
`E[1/(X+1)]` by `a+1` replaces `C(a,j)/(j+1)` by `C(a+1,j+1)`.
Vandermonde's identity then gives

```text
C(b,r+1) + (a+1) C(a+b,r) E[1/(X+1)] = C(a+b+1,r+1).
```

[HypergeometricInverse.agda](../src/Probability/HypergeometricInverse.agda)
proves this identity in rational arithmetic and its normalized form when the
sampling shell has nonzero size. The denominators `j+1` are positive. The
normalized sum uses the overlap histogram directly.
[HypergeometricExpectation.agda](../src/Probability/HypergeometricExpectation.agda)
proves the same expression for any finite distribution whose weights match
that histogram, and derives the upper bound. Its example verifies the
three-point distribution `(1/6, 2/3, 1/6)` and expectation `5/9`.
The histogram identity is a form of the equality in Filmus, O'Donnell and Wu,
[Lemma 3](https://arxiv.org/abs/1809.03546); the paper also states an upper
bound.

[HypergeometricSampling.agda](../src/Probability/HypergeometricSampling.agda)
constructs the distribution from the fixed-weight words themselves. Its
weight at `j` is the number of sampled words with overlap `j`, divided by
`C(n,r)`. The assumption `r ≤ n` makes the denominator positive. The
overlap counts sum to `C(n,r)` by Vandermonde's identity, so these weights
form a probability distribution. `Sample.inverse-bound` applies the
reciprocal-moment bound to this distribution. The checked four-position
example computes the three probabilities and the expectation above directly
from the word counts. `Sample.expectation` expresses any rational function
of the overlap as a normalized sum against those same counts.
`BinomialMoment.moment` applies the existing binomial-moment count to this
distribution. For the four-position example, `E[C(X,1)] = 1`.

For a shift by `t` positions, `inverse-numerator-general` separates the
first `t` terms from Vandermonde's sum. `shifted-absorption` counts nested
subsets in two orders: choosing `t+j` elements and then `t` of them gives
the same count as choosing `t` first and then `j` of the remaining `a`.
For example, `C(4,3) C(3,2) = C(4,2) C(2,1) = 12`.
`Sample.inverse-binomial-moment` combines these counts with the normalized
sampling law to give an exact identity for `E[1/C(t+X,t)]`, for every
natural `t`. This reciprocal binomial coefficient is `t!` divided by the
product `(X+1)⋯(X+t)`. The identity keeps the positive coefficient
`C(t+a,t)` on the left and avoids an extra division. In the four-position
example, `E[1/C(X+2,2)] = 5/12`.

**Exercise.** Compute `E[C(X, 2)]` for a uniform three-subset of six positions
when three positions are marked. Check the answer by choosing the marked pair
first.
