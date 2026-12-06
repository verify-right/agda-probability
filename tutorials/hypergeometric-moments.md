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
`X = |A ∩ V|`. For `k ≤ w` and `k ≤ |A|`, count pairs `(S, V)` with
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
proves the count as `overlap-binomial-moment-n`, writing `w = k + r`. It
also proves `overlap-binomial-moment`, whose form remains valid without the
assumption `k ≤ |A|`. The proof evaluates the existing overlap histogram,
shifts away terms below `k`, applies the nested-subset identity, and sums by
Vandermonde's convolution. The small example above is checked by computation.
These are exact finite counting statements; normalization and asymptotic tail
bounds are separate steps. Filmus, O'Donnell and Wu discuss the hypergeometric
law and an inverse moment in [§2.3](https://arxiv.org/abs/1809.03546).

**Exercise.** Compute `E[C(X, 2)]` for a uniform three-subset of six positions
when three positions are marked. Check the answer by choosing the marked pair
first.
